-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Envelope
public import Segments.MomentsQ

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Primary

open Cap Box.Data

/-- Endpoint quantities sufficient to justify all roundings of a cap interval.
The five lower endpoints are rounded towards zero on nonnegative inputs. -/
structure Ends (α : Type*) where
  peak : α
  vl : α
  vu : α
  xl : α
  xu : α
  r₀ : α
  F3l : α
  F3u : α
  F5l : α
  Wu : α

namespace Ends

def down10 (a : ℚ) : ℚ := (⌊10000000000*a⌋₊ : ℚ) / 10000000000

/-- Endpoints l,r of the cap interval. Base dimension h. -/
def make (h : ℕ) (l r : ℚ) : Ends ℚ :=
  let D := 6 / ((h:ℚ)+7)
  let d := 1-D
  let vl := down10 (vq h l)
  let vu := ceil10 (vq h r)
  let ratio := if vl = 0 then 1 else min 1 (ceil10 (h * mq h l / (3*vl)))
  ⟨down10 (1/Pq h l), vl, vu, D*(up vl-1/100000000), D*up vu, ratio,
   down10 (Fq h l d D 3), ceil10 (Fq h r d D 3), down10 (Fq h l d D 5),
   ceil10 (W12Rat h (Pq h r) r d D)⟩

def toReal (a : Ends ℚ) : Ends ℝ :=
  ⟨a.peak,a.vl,a.vu,a.xl,a.xu,a.r₀,a.F3l,a.F3u,a.F5l,a.Wu⟩

structure Valid (a : Ends ℝ) (h : ℕ) (c : ℝ) : Prop where
  peak_le : a.peak ≤ 1/P h c
  xl_nonneg : 0 ≤ a.xl
  xl_le : a.xl ≤ High.D ((h:ℝ)+1) * Real.sqrt (v h c)
  xu_ge : High.D ((h:ℝ)+1) * Real.sqrt (v h c) ≤ a.xu
  rate : (h:ℝ)*m h c/(3*v h c) ≤ a.r₀
  third_lo : a.F3l ≤ F h c (1-High.D ((h:ℝ)+1)) (High.D ((h:ℝ)+1)) 3
  third_hi : F h c (1-High.D ((h:ℝ)+1)) (High.D ((h:ℝ)+1)) 3 ≤ a.F3u
  fifth_lo : a.F5l ≤ F h c (1-High.D ((h:ℝ)+1)) (High.D ((h:ℝ)+1)) 5
  inv_hi : F h c (1-High.D ((h:ℝ)+1)) (High.D ((h:ℝ)+1)) (-1)-1 ≤ a.Wu

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

def convert (h I : α) (a : Ends α) : Band α :=
  let n := h+1
  let D := 6/(h+7)
  let d := 1-D
  let δ := min (11/40) (a.peak/(h+3))
  let B := d+D*δ
  let ε := 9*D*δ^4/B*a.r₀*I
  let base := K n*(1+3*D/(4*d))
  let V := if 0 < a.xl then min base (K n*a.Wu/a.xl^2) else base
  let A := max (3-3*D/4) ((a.F3l-1)/a.xu^2)
  ⟨n,a.xl,a.xu,A,δ,B,ε,a.F5l,a.F3u,V⟩

end Ends

namespace Band

def toReal (a : Band ℚ) : Band ℝ :=
  ⟨a.n,a.xl,a.xu,a.a,a.δ,a.B,a.ε,a.F₅,a.F₃,a.V⟩

def admissible (a : Band ℚ) :=
  0 < a.δ ∧ 0 < a.B ∧ a.B^2 ≤ 2*(1-6/(a.n+6))^2

def pass (a : Band ℚ) (l m : ℚ) : Prop :=
  a.admissible ∧ (a.impossible l m ∨ a.allowed l m ∧ (a.box l m).Accept)

instance (a : Band ℚ) : Decidable a.admissible := by unfold admissible; infer_instance
instance (a : Band ℚ) (l m : ℚ) : Decidable (a.pass l m) := by unfold pass; infer_instance

theorem cast_convert (a : Ends ℚ) (h I : ℚ) :
    (Ends.convert h I a).toReal = Ends.convert (h:ℝ) (I:ℝ) a.toReal := by
  unfold Ends.convert toReal Ends.toReal
  dsimp only
  split_ifs <;> simp_all [K, ratio, Rat.cast_min, Rat.cast_max]
  linarith

theorem cast_box (p : Band ℚ) (l m : ℚ) :
    (p.box l m).toReal = p.toReal.box l m := by
  simp only [box,toReal,Box.Data.toReal,ft,beta,gain,tighten,lower,upper,floor,floorAt,
    eta, K, ratio]
  push_cast
  rfl

theorem cast_impossible (p : Band ℚ) (l m : ℚ) :
    p.impossible l m ↔ p.toReal.impossible l m := by
  simp only [impossible,toReal,ft]
  norm_cast

theorem cast_allowed (p : Band ℚ) (l m : ℚ) :
    p.allowed l m ↔ p.toReal.allowed l m := by
  have hf : p.toReal.floor l m = (p.floor l m : ℝ) := by
    simp only [toReal,floor,lower,upper,tighten,ft,floorAt]
    push_cast
    rfl
  have hk : K p.toReal.n = ((K p.n : ℚ) : ℝ) := by
    simp [toReal, K, ratio]
  have he : eta p.toReal.n = ((eta p.n : ℚ) : ℝ) := by
    simp [toReal,eta,K,ratio]
  rw [allowed, allowed, hf, he, hk]
  simp only [toReal,beta,gain]
  norm_cast

end Band
end Primary
end Segments
