-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastQ
public import Segments.BoxDefs

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false

-- Section 6 numerical box test and transfer to rationals.
namespace Fast

def boxVal (d : Box.Data Q) : Box.Data ℚ :=
  ⟨d.h.val, d.xlo.val, d.xhi.val, d.ylo.val, d.yhi.val, d.ulo.val, d.uhi.val,
    d.fstar.val, d.β.val, d.e.val, d.η.val, d.lam.val, d.V.val⟩

def roundsVal (w : Box.Rounds Q) : Box.Rounds ℚ :=
  ⟨w.sqrtMK.val, w.m.val, w.sn.val, w.r.val⟩

/-- Eight Newton steps from a coarse decimal scale give a candidate.
Check both defining inequalities,
falling back to the library root for any candidate that misses. -/
def rootCandidate (a : ℕ) : ℕ :=
  let step := fun x => Nat.div (Nat.add x (Nat.div a x)) 2
  let x := bif Nat.ble a 10000000000000000 then
    bif Nat.ble a 100000000000000 then
      bif Nat.ble a 1000000000000 then 1000000 else 10000000
    else 100000000
  else 500000000
  step (step (step (step (step (step (step (step x)))))))

def root (a : ℕ) : ℕ :=
  let s := rootCandidate a
  bif Nat.ble (Nat.mul s s) a && Nat.blt a (Nat.mul (Nat.succ s) (Nat.succ s)) then s
  else a.sqrt

theorem root_eq (a : ℕ) : root a = a.sqrt := by
  let s := rootCandidate a
  change (bif Nat.ble (s*s) a && Nat.blt a ((s+1)*(s+1)) then s else a.sqrt) = _
  cases h : Nat.ble (s*s) a && Nat.blt a ((s+1)*(s+1))
  · rfl
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    exact Nat.eq_sqrt.mpr h

def up (x : Q) : Q :=
  ⟨root (x.down 10000000000000000) + 1, 0, 100000000, by decide⟩

def ceil10 (x : Q) : Q :=
  ⟨x.upNat 10000000000, 0, 10000000000, by decide⟩

@[simp] theorem val_up (x : Q) : (up x).val = Box.Data.up x.val := by
  simp [up, root_eq, Q.val, Box.Data.up]

@[simp] theorem val_ceil10 (x : Q) : (ceil10 x).val = Box.Data.ceil10 x.val := by
  simp [ceil10, Q.val, Box.Data.ceil10]

/-- A fixed-length sum without constructing a finite set during reduction. -/
def series (n : ℕ) (f : ℕ → Q) : Q :=
  Nat.rec 0 (fun i s => s + f i) n

@[simp] theorem val_series (n : ℕ) (f : ℕ → Q) :
    (series n f).val = ∑ i ∈ Finset.range n, (f i).val := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    change (series n f + f n).val = _
    rw [Q.val_add, ih, Finset.sum_range_succ]

variable (d : Box.Data Q) (w : Box.Rounds Q)

def Llo : Q := d.β * d.ylo + d.ulo * d.xlo * d.e
def Lhi : Q := d.β * d.yhi + d.uhi * d.xhi * d.e
def Tlo : Q := (max 0 (d.ylo - d.uhi * d.xhi)).scale 2
def Thi : Q := (d.yhi - d.ulo * d.xlo).scale 2

def Mplus : Q :=
  let B := (d.lam * d.η.plus 1).plus 1
  d.V - (d.η + d.lam * Q.sq d.η / (d.lam.plus 1)) * Q.sq (Tlo d) -
    (d.lam.plus 1) * Q.sq (max 0 (Llo d - B * Thi d / (d.lam.plus 1)))

def Splus : Q :=
  let A := d.lam.plus 1 + 1 / d.h
  let B := (d.lam * d.η.plus 1).plus 1
  d.V - (d.η + (d.η.plus 1) / d.h) * B / A * Q.sq (Tlo d) -
    A * Q.sq (max 0 (Llo d - B * Thi d / A))

def ratio (h : Q) : Q := (h + 1) * (h + 2) / ((h + 3) * (h + 4))
def K (h : Q) : Q := 549 / 100 * ratio h
def eta (h : Q) : Q := (1 - ratio h) / (K h - h * (1 - ratio h))
def fourth (h : Q) : Q := 6 * (h + 1) * (h + 2) / ((h + 3) * (h + 4)) - 1

def Dstar (z : Q) : Q := Q.sq (max 0 (Llo d - d.xhi * z))
def Nplus (z : Q) : Q := K d.h - (eta d.h + 1 / d.h) * Dstar d z
def NzeroPlus (z : Q) : Q := K d.h - eta d.h * Dstar d z

-- Adds an integer without multiplying by an extra denominator of one.
local infixr:65 " ⊞ " => fun (k : ℕ) (x : Q) => x.plus k

def C0 (t : Q) : Q :=
  (420 ⊞ t * (280 ⊞ t * (210 ⊞ t * (168 ⊞ t * (140 ⊞ t * (120 ⊞ t * 105)))))) / 840 +
    t^7 / (9 * (1 - t))

def Y0 : Q := max d.fstar (d.ylo / d.xhi)
def tail : Q := Q.sq d.yhi * C0 (d.xhi * d.yhi)
def Gminus : Q := (d.β - 1) * Y0 d + d.ulo * d.e - tail d

def sufficient : Q :=
  Mplus d / 6 + (Q.sq (Lhi d) / d.h + w.sn) / (3 * (1 + d.xlo * Llo d / d.h))

def invcost : Q :=
  let r₁ := d.xhi * w.m
  NzeroPlus d w.sqrtMK * (1 + r₁) * (1/2 + r₁/6)

def bmax (r : Q) : Q := (2 + r) * Q.sq (1 - r) / (6 * (1 + r))

/-- Horner form with denominator 2520 for the three fixed degrees in
the Hermite test. All coefficients are exact integers. -/
def logSum (n : ℕ) (q : Q) : Q :=
  let rest :=
    if n = 10 then 315 ⊞ q * (280 ⊞ q * 252)
    else if n = 8 then 315 else 0
  if n = 10 ∨ n = 8 ∨ n = 7 then
    q * (2520 ⊞ q * (1260 ⊞ q * (840 ⊞ q * (630 ⊞ q * (504 ⊞
      q * (420 ⊞ q * (360 ⊞ q * rest))))))) / 2520
  else series n (fun i => q^(i+1) / (Q.nat i + 1))

@[simp] theorem val_logSum (n : ℕ) (q : Q) :
    (logSum n q).val = ∑ i ∈ Finset.range n, q.val^(i+1) / (↑i + 1) := by
  by_cases h : n = 10 ∨ n = 8 ∨ n = 7
  · rcases h with rfl | rfl | rfl <;> norm_num [logSum, Finset.sum_range_succ] <;> ring
  · simp [logSum, h]

def truncF (n : ℕ) (b q : Q) : Q :=
  q / (1 - q) - logSum n q -
    b * Q.sq (q / (1 - q))

def derivF (b q : Q) : Q := q / Q.sq (1 - q) - b.scale 2 * q / (1 - q)^3

def A0 (h r b : Q) : Q :=
  let a := r / h
  (truncF 10 b r - truncF 8 b (-a)) / Q.sq (r + a) - derivF b (-a) / (r + a)

def B0 (h r b : Q) : Q := derivF b (-(r / h)) + (r / h).scale 2 * A0 h r b

def Cstar (h r b : Q) : Q :=
  let a := r / h
  h * (truncF 7 b (-a) + a * derivF b (-a) + Q.sq a * A0 h r b)

def hermite (b : Q) : Q :=
  let B := B0 d.h w.r b
  b * Mplus d + max (A0 d.h w.r b - B / (2 * (1 + w.r))) 0 * NzeroPlus d w.sqrtMK +
    B * (d.yhi / d.xlo + tail d) + Cstar d.h w.r b / Q.sq d.xlo

def hermitePass (b : Q) : Bool :=
  (B0 d.h w.r b).nonneg && (Cstar d.h w.r b).nonneg && Q.lt (hermite d w b) (Gminus d)

def test : Bool :=
  Q.lt (Thi d) (Tlo d) || (Mplus d).negative || (Splus d).negative ||
  (d.ulo.positive && ((Nplus d w.sqrtMK).negative || (Q.lt (d.xhi * d.yhi) 1 &&
    (Q.lt (sufficient d w) (Gminus d) || Q.lt (invcost d w) (Gminus d) ||
      (d.xlo.positive && w.r.positive && Q.lt w.r (3/5) &&
        (hermitePass d w 0 || hermitePass d w (bmax w.r)))))))

def rounds : Box.Rounds Q :=
  let z := up (Mplus d * K d.h)
  ⟨z, up (Mplus d), up (Splus d * Nplus d z), ceil10 (d.xhi * up (fourth d.h))⟩

def accept : Bool := test d (rounds d)

@[simp] theorem val_Llo :
    (Llo d).val = Box.Data.Llo (boxVal d) := by
  simp [Llo, Box.Data.Llo, boxVal]

@[simp] theorem val_Lhi :
    (Lhi d).val = Box.Data.Lhi (boxVal d) := by
  simp [Lhi, Box.Data.Lhi, boxVal]

@[simp] theorem val_Tlo :
    (Tlo d).val = Box.Data.Tlo (boxVal d) := by
  simp [Tlo, Box.Data.Tlo, boxVal]

@[simp] theorem val_Thi :
    (Thi d).val = Box.Data.Thi (boxVal d) := by
  simp [Thi, Box.Data.Thi, boxVal]

@[simp] theorem val_Mplus :
    (Mplus d).val = Box.Data.Mplus (boxVal d) := by
  simp [Mplus, Box.Data.Mplus, boxVal]

@[simp] theorem val_Splus :
    (Splus d).val = Box.Data.Splus (boxVal d) := by
  simp [Splus, Box.Data.Splus, boxVal]

@[simp] theorem val_ratio (h : Q) :
    (ratio h).val = Box.Data.ratio h.val := by
  simp [ratio, Box.Data.ratio]

@[simp] theorem val_K (h : Q) :
    (K h).val = Box.Data.K h.val := by
  simp [K, Box.Data.K]

@[simp] theorem val_eta (h : Q) :
    (eta h).val = Box.Data.eta h.val := by
  simp [eta, Box.Data.eta]

@[simp] theorem val_fourth (h : Q) :
    (fourth h).val = Box.Data.fourth h.val := by
  simp [fourth, Box.Data.fourth]

@[simp] theorem val_Dstar (z : Q) :
    (Dstar d z).val = Box.Data.Dstar (boxVal d) z.val := by
  simp [Dstar, Box.Data.Dstar, boxVal]

@[simp] theorem val_Nplus (z : Q) :
    (Nplus d z).val = Box.Data.Nplus (boxVal d) z.val := by
  simp [Nplus, Box.Data.Nplus, boxVal]

@[simp] theorem val_NzeroPlus (z : Q) :
    (NzeroPlus d z).val = Box.Data.NzeroPlus (boxVal d) z.val := by
  simp [NzeroPlus, Box.Data.NzeroPlus, boxVal]

@[simp] theorem val_C0 (t : Q) :
    (C0 t).val = Box.Data.C0 t.val := by
  norm_num [C0, Box.Data.C0, Finset.sum_range_succ]
  ring

@[simp] theorem val_Y0 :
    (Y0 d).val = Box.Data.Y0 (boxVal d) := by
  simp [Y0, Box.Data.Y0, boxVal]

@[simp] theorem val_tail :
    (tail d).val = Box.Data.tail (boxVal d) := by
  simp [tail, Box.Data.tail, boxVal]

@[simp] theorem val_Gminus :
    (Gminus d).val = Box.Data.Gminus (boxVal d) := by
  simp [Gminus, Box.Data.Gminus, boxVal]

@[simp] theorem val_sufficient :
    (sufficient d w).val = Box.Data.sufficient (boxVal d) (roundsVal w) := by
  simp [sufficient, Box.Data.sufficient, boxVal, roundsVal]

@[simp] theorem val_invcost :
    (invcost d w).val = Box.Data.invcost (boxVal d) (roundsVal w) := by
  simp [invcost, Box.Data.invcost, boxVal, roundsVal]

@[simp] theorem val_bmax (r : Q) :
    (bmax r).val = Box.Data.bmax r.val := by
  simp [bmax, Box.Data.bmax]

@[simp] theorem val_truncF (n : ℕ) (b : Q) (q : Q) :
    (truncF n b q).val = Box.Data.truncF n b.val q.val := by
  simp [truncF, Box.Data.truncF]

@[simp] theorem val_derivF (b : Q) (q : Q) :
    (derivF b q).val = Box.Data.derivF b.val q.val := by
  simp [derivF, Box.Data.derivF]

@[simp] theorem val_A0 (h : Q) (r : Q) (b : Q) :
    (A0 h r b).val = Box.Data.A0 h.val r.val b.val := by
  simp [A0, Box.Data.A0]

@[simp] theorem val_B0 (h : Q) (r : Q) (b : Q) :
    (B0 h r b).val = Box.Data.B0 h.val r.val b.val := by
  simp [B0, Box.Data.B0]

@[simp] theorem val_Cstar (h : Q) (r : Q) (b : Q) :
    (Cstar h r b).val = Box.Data.Cstar h.val r.val b.val := by
  simp [Cstar, Box.Data.Cstar]

@[simp] theorem val_hermite (b : Q) :
    (hermite d w b).val = Box.Data.hermite (boxVal d) (roundsVal w) b.val := by
  simp [hermite, Box.Data.hermite, boxVal, roundsVal]

@[simp] theorem hermitePass_iff (b : Q) :
    hermitePass d w b = true ↔ (boxVal d).HermitePass (roundsVal w) b.val := by
  simp [hermitePass, Box.Data.HermitePass, boxVal, roundsVal, and_assoc]

@[simp] theorem test_iff : test d w = true ↔ (boxVal d).Test (roundsVal w) := by
  simp [test, Box.Data.Test, boxVal, roundsVal, and_assoc, or_assoc]

@[simp] theorem val_rounds : roundsVal (rounds d) = (boxVal d).rounds := by
  simp [rounds, Box.Data.rounds, boxVal, roundsVal]

theorem accept_iff : accept d = true ↔ (boxVal d).Accept := by
  rw [accept, test_iff, val_rounds, Box.Data.Accept]

/-- Standalone entry point for a precomputed rational box. -/
def acceptRat (a : Box.Data ℚ) : Bool :=
  accept ⟨Q.ofRat a.h, Q.ofRat a.xlo, Q.ofRat a.xhi, Q.ofRat a.ylo, Q.ofRat a.yhi,
    Q.ofRat a.ulo, Q.ofRat a.uhi, Q.ofRat a.fstar, Q.ofRat a.β, Q.ofRat a.e,
    Q.ofRat a.η, Q.ofRat a.lam, Q.ofRat a.V⟩

theorem acceptRat_iff (a : Box.Data ℚ) : acceptRat a = true ↔ a.Accept := by
  simp [acceptRat, accept_iff, boxVal]

end Fast
end Segments
