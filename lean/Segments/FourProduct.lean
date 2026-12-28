-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourProductReal
public import Segments.Box

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
namespace FourProduct

-- The rounded product test of Section 6.

open Real Traceless Box

/-! `Supplement d` is the extra test alone. Use `Accept d` in place of
`d.Accept` to add this branch to the usual leaf test. The theorem
`strict_of_accept` has the same analytic inputs as `Box.strict_of_accept`. -/

section Formula

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- The rounded bracket. The parameter r bounds the square root of S₊/6. -/
def bracket (d : Data α) (r : α) : α :=
  d.Llo^2/3 + d.xlo*d.Llo^3/27 - (1 + d.xhi*d.Lhi/3)*d.Splus/2 -
    d.xhi*d.Splus*r/3

/-- The bracket can have either sign, so take the lesser endpoint product. -/
def lower (d : Data α) (r : α) : α :=
  let B := bracket d r
  (d.β-1)*d.Y0 + d.ulo*d.e - d.yhi*d.Lhi + min (d.ulo*B) (d.uhi*B)

end Formula

/-- Section 6 stops the primary test when the lower endpoint of u vanishes.
The dimension field stores h = n - 1. -/
def Supplement (d : Data ℚ) : Prop :=
  d.h = 3 ∧ 0 < d.ulo ∧
  d.xhi * Data.up (2*d.Splus/3) < 1 + d.xlo*d.Llo/3 ∧
  0 < lower d (Data.up (d.Splus/6))

instance (d : Data ℚ) : Decidable (Supplement d) := by unfold Supplement; infer_instance

def Accept (d : Data ℚ) : Prop := d.Accept ∨ Supplement d

instance (d : Data ℚ) : Decidable (Accept d) := by unfold Accept; infer_instance

variable {C : Mat 3} {x y u L T S : ℝ}

section RealBounds

variable {d : Data ℝ} {q r : ℝ}

private theorem bracket_le (p : d.Encloses x y u)
    (hl₀ : 0 ≤ d.Llo) (hl : d.Llo ≤ L) (hl' : L ≤ d.Lhi)
    (hs₀ : 0 ≤ S) (hs : S ≤ d.Splus) (hr : √(d.Splus/6) ≤ r) :
    bracket d r ≤ L^2/3 + x*L^3/27 - (1+x*L/3)*S/2 - x*S*√(S/6)/3 := by
  have hx₀ := p.xlo_nonneg
  have hxl := p.xlo_le
  have hxu := p.le_xhi
  have hx := hx₀.trans hxl
  have hxh := hx.trans hxu
  have hL := hl₀.trans hl
  have hLh := hL.trans hl'
  have hS := hs₀.trans hs
  have hr' := (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hs
    (show (0:ℝ) ≤ 6 by norm_num))).trans hr
  have hr₀ := (Real.sqrt_nonneg _).trans hr
  unfold bracket
  gcongr

private theorem endpoint_le (p : d.Encloses x y u) (B : ℝ) :
    min (d.ulo*B) (d.uhi*B) ≤ u*B := by
  rcases le_total 0 B with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right p.ulo_le h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right p.le_uhi h)

/-- Real interval version of the test. Only the two upward root bounds
and the reduced-mean guard are needed to bound the scaled determinant. -/
theorem rounded_lower (hd : d.h = 3) (hc : C.PosDef)
    (a : Inputs C x y u d.β d.e L T d.η d.lam d.V) (p : d.Encloses x y u)
    (hT : T = 2 * (y - u*x)) (ht : 0 ≤ T) (hη : 0 ≤ d.η)
    (hq : √(2*d.Splus/3) ≤ q) (hr : √(d.Splus/6) ≤ r)
    (hg : d.xhi*q < 1 + d.xlo*d.Llo/3) :
    lower d r ≤ (u*C.det-1)/x^2 := by
  obtain ⟨hl₀, hl, hl', htlo, hthi⟩ := Data.bound_LT p a.hβ a.he a.hL hT ht
  have hd₀ : 0 < d.h := by rw [hd]; norm_num
  have hs := (Data.bound_scatter hd₀ hη a.hlam hl htlo hthi).2
  rw [hd] at hs
  have b := bounds hc a
  norm_num only [Nat.cast_ofNat] at b
  have hguard : x * √(2 * Sstar 3 d.η d.lam d.V L T / 3) < 1 + x*L/3 := by
    have hx := a.hx.le
    have hx₀ := p.xlo_nonneg
    have hL := a.L_nonneg
    have hxh := hx.trans p.le_xhi
    calc
      _ ≤ d.xhi * √(2*d.Splus/3) := by gcongr; exact p.le_xhi
      _ ≤ d.xhi*q := mul_le_mul_of_nonneg_left hq hxh
      _ < 1 + d.xlo*d.Llo/3 := hg
      _ ≤ _ := by gcongr; exact p.xlo_le
  refine le_trans ?_ (product_of_bounds hc a b hguard)
  have hY : d.Y0 ≤ y / x :=
    max_le p.fstar_le (div_le_div₀ a.hy p.ylo_le a.hx p.le_xhi)
  have hfirst := add_le_add (mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr a.hβ))
    (mul_le_mul_of_nonneg_right p.ulo_le a.he.le)
  have hyL := mul_le_mul p.le_yhi hl' a.L_nonneg (a.hy.trans p.le_yhi)
  have hB := bracket_le p hl₀ hl hl' b.S_nonneg hs hr
  rw [mul_div_assoc]
  exact add_le_add (sub_le_sub hfirst hyL)
    ((endpoint_le p _).trans (mul_le_mul_of_nonneg_left hB a.hu.le))

end RealBounds

section RationalBounds

variable {d : Data ℚ}

theorem cast_lower (d : Data ℚ) (r : ℚ) : lower d.toReal r = (↑(lower d r) : ℝ) := by
  simp only [lower, bracket, Data.cast_Splus]
  simp only [Data.Llo, Data.Lhi, Data.Y0, Data.toReal]
  push_cast
  rfl

/-- The paper's two integer square roots certify the real lower bound. -/
theorem rational_lower (hd : d.h = 3) (hc : C.PosDef)
    (a : Inputs C x y u d.toReal.β d.toReal.e L T d.toReal.η d.toReal.lam d.toReal.V)
    (p : d.toReal.Encloses x y u)
    (hT : T = 2 * (y - u*x)) (ht : 0 ≤ T) (hη : 0 ≤ d.toReal.η)
    (hg : d.xhi * Data.up (2*d.Splus/3) < 1 + d.xlo*d.Llo/3) :
    (↑(lower d (Data.up (d.Splus/6))) : ℝ) ≤ (u*C.det-1)/x^2 := by
  have hd' : d.toReal.h = 3 := by change (d.h : ℝ) = 3; exact_mod_cast hd
  have hq := Data.sqrt_le_up (2*d.Splus/3)
  have hr := Data.sqrt_le_up (d.Splus/6)
  push_cast at hq hr
  rw [← Data.cast_Splus] at hq hr
  rw [← cast_lower]
  refine rounded_lower hd' hc a p hT ht hη hq hr ?_
  have hl : d.toReal.Llo = (d.Llo : ℝ) := by
    simp only [Data.Llo, Data.toReal]
    push_cast
    rfl
  rw [hl]
  simp only [Data.toReal]
  exact_mod_cast hg

/-- The direct product test alone needs no Hermite eigenvalue bound. -/
theorem strict_of_supplement (hc : C.PosDef)
    (a : Inputs C x y u d.toReal.β d.toReal.e L T d.toReal.η d.toReal.lam d.toReal.V)
    (p : d.toReal.Encloses x y u)
    (hT : T = 2 * (y - u*x)) (ht : 0 ≤ T) (hη : 0 ≤ d.toReal.η)
    (test : Supplement d) : 1 < u*C.det := by
  obtain ⟨hd, _, hg, hpos⟩ := test
  have hp : (0:ℝ) < ↑(lower d (Data.up (d.Splus/6))) := by exact_mod_cast hpos
  have hs := hp.trans_le (rational_lower hd hc a p hT ht hη hg)
  rw [lt_div_iff₀ (sq_pos_of_pos a.hx), zero_mul, sub_pos] at hs
  exact hs

/-- Soundness of the combined leaf test, in the same argument order as
`Box.strict_of_accept`. Only the h = 3 branch uses the direct product. -/
theorem strict_of_accept {h : ℕ} {C : Mat h} (hh : 2 ≤ h) (hd : d.toReal.h = h)
    (hc : C.PosDef)
    (a : Inputs C x y u d.toReal.β d.toReal.e L T d.toReal.η d.toReal.lam d.toReal.V)
    (p : d.toReal.Encloses x y u)
    (hT : T = 2 * (y - u*x)) (ht : 0 ≤ T) (hη : 0 ≤ d.toReal.η)
    (hq : ∀ i, |Spectral.q hc i| ≤ x * √(Data.fourth h))
    (test : Accept d) : 1 < u*C.det := by
  rcases test with hb | hp
  · exact Box.strict_of_accept hh hd hc a p hT ht hη hq hb
  have hd' : d.toReal.h = 3 := by change (d.h : ℝ) = 3; exact_mod_cast hp.1
  have he : h = 3 := by exact_mod_cast hd.symm.trans hd'
  subst h
  exact strict_of_supplement hc a p hT ht hη hp

end RationalBounds
end FourProduct
end Segments
