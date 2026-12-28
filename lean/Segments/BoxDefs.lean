-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
namespace Box

-- Terminal box tests of Section 6.

/-! Integration. Use `d : Segments.Box.Data ℚ`, with `h = n - 1` and
`ylo = l'` (after tightening). The numerical goal is `d.Accept`.
For the analytic hypotheses of `Box.strict_of_accept` use `d.toReal` and
`d.toReal.Encloses x y u`. The test computes all four upward square roots
and rounds the Hermite radius. For real endpoints with supplied upward
bounds use `Box.strict_of_test` with `d.Test w` and `d.Rounded w`. -/

structure Data (α : Type*) where
  h : α
  xlo : α
  xhi : α
  ylo : α
  yhi : α
  ulo : α
  uhi : α
  fstar : α
  β : α
  e : α
  η : α
  lam : α
  V : α

/-- Upper bounds for √(M₊ K_h), √M₊, √(S₊ N₊), and the final radius. -/
structure Rounds (α : Type*) where
  sqrtMK : α
  m : α
  sn : α
  r : α

namespace Data

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
variable (d : Data α) (w : Rounds α)

def Llo : α := d.β * d.ylo + d.ulo * d.xlo * d.e
def Lhi : α := d.β * d.yhi + d.uhi * d.xhi * d.e
def Tlo : α := 2 * max 0 (d.ylo - d.uhi * d.xhi)
def Thi : α := 2 * (d.yhi - d.ulo * d.xlo)

def Mplus : α :=
  let B := 1 + d.lam * (1 + d.η)
  d.V - (d.η + d.lam * d.η^2 / (1 + d.lam)) * d.Tlo^2 -
    (1 + d.lam) * (max 0 (d.Llo - B * d.Thi / (1 + d.lam)))^2

def Splus : α :=
  let A := 1 + d.lam + 1 / d.h
  let B := 1 + d.lam * (1 + d.η)
  d.V - (d.η + (1 + d.η) / d.h) * B / A * d.Tlo^2 -
    A * (max 0 (d.Llo - B * d.Thi / A))^2

def ratio (h : α) : α := (h + 1) * (h + 2) / ((h + 3) * (h + 4))
def K (h : α) : α := 549 / 100 * ratio h
def eta (h : α) : α := (1 - ratio h) / (K h - h * (1 - ratio h))
def fourth (h : α) : α := 6 * (h + 1) * (h + 2) / ((h + 3) * (h + 4)) - 1

def Dstar (sqrtMK : α) : α := (max 0 (d.Llo - d.xhi * sqrtMK))^2
def Nplus (sqrtMK : α) : α := K d.h - (eta d.h + 1 / d.h) * d.Dstar sqrtMK
def NzeroPlus (sqrtMK : α) : α := K d.h - eta d.h * d.Dstar sqrtMK

def C0 (t : α) : α :=
  (∑ i ∈ Finset.range 7, t^i / ((i : α) + 2)) + t^7 / (9 * (1 - t))

def Y0 : α := max d.fstar (d.ylo / d.xhi)
def tail : α := d.yhi^2 * C0 (d.xhi * d.yhi)
def Gminus : α := (d.β - 1) * d.Y0 + d.ulo * d.e - d.tail

def sufficient : α :=
  d.Mplus / 6 + (d.Lhi^2 / d.h + w.sn) / (3 * (1 + d.xlo * d.Llo / d.h))

def invcost : α :=
  let r₁ := d.xhi * w.m
  d.NzeroPlus w.sqrtMK * (1 + r₁) * (1/2 + r₁/6)

def bmax (r : α) : α := (2 + r) * (1 - r)^2 / (6 * (1 + r))

def truncF (n : ℕ) (b q : α) : α :=
  q / (1 - q) - (∑ i ∈ Finset.range n, q^(i+1) / ((i : α) + 1)) -
    b * (q / (1 - q))^2

def derivF (b q : α) : α := q / (1 - q)^2 - 2 * b * q / (1 - q)^3

def A0 (h r b : α) : α :=
  let a := r / h
  (truncF 10 b r - truncF 8 b (-a)) / (r + a)^2 - derivF b (-a) / (r + a)

def B0 (h r b : α) : α := derivF b (-(r / h)) + 2 * (r / h) * A0 h r b

def Cstar (h r b : α) : α :=
  let a := r / h
  h * (truncF 7 b (-a) + a * derivF b (-a) + a^2 * A0 h r b)

def hermite (b : α) : α :=
  let B := B0 d.h w.r b
  b * d.Mplus + max (A0 d.h w.r b - B / (2 * (1 + w.r))) 0 * d.NzeroPlus w.sqrtMK +
    B * (d.yhi / d.xlo + d.tail) + Cstar d.h w.r b / d.xlo^2

def HermitePass (b : α) : Prop :=
  0 ≤ B0 d.h w.r b ∧ 0 ≤ Cstar d.h w.r b ∧ d.hermite w b < d.Gminus

instance (b : α) : Decidable (d.HermitePass w b) := by unfold HermitePass; infer_instance

/-- The explicit product check makes the log domain independent of how
the caller computed ulo. For the paper's ulo it follows from 0 < ulo. -/
def Test : Prop :=
  d.Thi < d.Tlo ∨ d.Mplus < 0 ∨ d.Splus < 0 ∨
  (0 < d.ulo ∧ (d.Nplus w.sqrtMK < 0 ∨ (d.xhi * d.yhi < 1 ∧
    (d.sufficient w < d.Gminus ∨ d.invcost w < d.Gminus ∨
      (0 < d.xlo ∧ 0 < w.r ∧ w.r < 3/5 ∧
        (d.HermitePass w 0 ∨ d.HermitePass w (bmax w.r)))))))

instance : Decidable (d.Test w) := by unfold Test; infer_instance

/-- Paper's upward rounding, with natural floor extending the unused
negative arguments in excluded boxes. -/
def up (a : ℚ) : ℚ := ((Nat.sqrt ⌊10000000000000000 * a⌋₊ : ℚ) + 1) / 100000000

def ceil10 (a : ℚ) : ℚ := (⌈10000000000 * a⌉₊ : ℚ) / 10000000000

def rounds (p : Data ℚ) : Rounds ℚ :=
  let sqrtMK := up (p.Mplus * K p.h)
  ⟨sqrtMK, up p.Mplus, up (p.Splus * p.Nplus sqrtMK), ceil10 (p.xhi * up (fourth p.h))⟩

def Accept (p : Data ℚ) : Prop := p.Test p.rounds

instance (p : Data ℚ) : Decidable p.Accept := by unfold Accept; infer_instance

def toReal (p : Data ℚ) : Data ℝ :=
  ⟨p.h, p.xlo, p.xhi, p.ylo, p.yhi, p.ulo, p.uhi, p.fstar, p.β, p.e, p.η, p.lam, p.V⟩

structure Encloses (p : Data ℝ) (x y u : ℝ) : Prop where
  xlo_nonneg : 0 ≤ p.xlo
  ylo_nonneg : 0 ≤ p.ylo
  ulo_nonneg : 0 ≤ p.ulo
  xlo_le : p.xlo ≤ x
  le_xhi : x ≤ p.xhi
  ylo_le : p.ylo ≤ y
  le_yhi : y ≤ p.yhi
  ulo_le : p.ulo ≤ u
  le_uhi : u ≤ p.uhi
  fstar_le : p.fstar ≤ y / x

structure Rounded (p : Data ℝ) (v : Rounds ℝ) : Prop where
  sqrtMK : Real.sqrt (p.Mplus * K p.h) ≤ v.sqrtMK
  m : Real.sqrt p.Mplus ≤ v.m
  sn : Real.sqrt (p.Splus * p.Nplus v.sqrtMK) ≤ v.sn
  r : p.xhi * Real.sqrt (fourth p.h) ≤ v.r

end Data

end Box
end Segments
