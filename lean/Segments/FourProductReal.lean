-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CubicProduct
public import Segments.Traceless

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
namespace FourProduct

-- The direct determinant inequality of Section 6.

open Real Traceless

/-- For three centered entries the other two squares cost at least half
the square of the first. Thus the reduced mean still gives positive factors. -/
private theorem shift_pos {a b c t g : ℝ} (hs : a + b + c = 0)
    (ht : a^2 + b^2 + c^2 ≤ t) (hg : √(2*t/3) < g) : 0 < g + a := by
  have ha : a = -(b+c) := by linarith only [hs]
  have hsq : a^2 ≤ 2*t/3 := by
    rw [ha] at ht ⊢
    nlinarith only [ht, sq_nonneg (b-c)]
  linarith only [Real.neg_sqrt_le_of_sq_le hsq, hg]

/-- Lower the common mean from m to g and use the scatter upper bound t
in the two subtractions in the centered cubic. -/
private theorem cubic_lower {a b c t g m : ℝ} (hs : a + b + c = 0)
    (ht : a^2 + b^2 + c^2 ≤ t) (hg : √(2*t/3) < g) (hm : g ≤ m) :
    g^3 - g*t/2 - t*√(t/6)/3 ≤ (m+a)*(m+b)*(m+c) := by
  have ha := shift_pos hs ht hg
  have hb := shift_pos (a := b) (b := a) (c := c) (by linarith only [hs])
    (by linarith only [ht]) hg
  have hc := shift_pos (a := c) (b := a) (c := b) (by linarith only [hs])
    (by linarith only [ht]) hg
  have hg₀ := (Real.sqrt_nonneg _).trans hg.le
  have ht₀ : 0 ≤ t := le_trans (by positivity) ht
  let s := a^2 + b^2 + c^2
  have hs₀ : 0 ≤ s := by unfold s; positivity
  calc
    _ ≤ g^3 - g*s/2 - s*√(s/6)/3 := by
      have hst : s ≤ t := ht
      gcongr
    _ ≤ (g+a)*(g+b)*(g+c) := centered_product_lower hs rfl
    _ ≤ _ := by
      have hma := ha.le.trans (add_le_add_left hm a)
      have hmb := hb.le.trans (add_le_add_left hm b)
      exact mul_le_mul (mul_le_mul (add_le_add_left hm a) (add_le_add_left hm b)
        hb.le hma) (add_le_add_left hm c) hc.le (mul_nonneg hma hmb)

variable {C : Mat 3} {x y u β e L T η lam V M S : ℝ}

/-- Expand the centered determinant with the trace and scatter bounds of §6.
Here h = 3, so the original dimension is four. -/
theorem det_lower (hc : C.PosDef) (a : Inputs C x y u β e L T η lam V)
    (b : Bounds C x L M S) (hg : x * √(2*S/3) < 1 + x*L/3) :
    1 + x*L + x^2 * (L^2/3 + x*L^3/27 - (1+x*L/3)*S/2 - x*S*√(S/6)/3) ≤
      C.det := by
  let s := (C-1).trace / 3
  let f := fun i => Spectral.p hc i - s
  have hsum : f 0 + f 1 + f 2 = 0 := by
    dsimp only [f, s]
    rw [Spectral.trace_H hc, Fin.sum_univ_three]
    ring
  have ht : f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 ≤ x^2*S := by
    have ht' := (div_le_iff₀ (sq_pos_of_pos a.hx)).mp b.hS
    unfold centered at ht'
    rw [Spectral.trace_shifted_H_sq hc, Fin.sum_univ_three, mul_comm S] at ht'
    norm_num only [Nat.cast_ofNat] at ht'
    exact ht'
  have hm : 1 + x*L/3 ≤ 1 + s := by
    unfold s
    linarith only [(le_div_iff₀ a.hx).mp a.hl]
  have hg' : √(2*(x^2*S)/3) < 1 + x*L/3 := by
    rw [show 2*(x^2*S)/3 = x^2*(2*S/3) by ring, Real.sqrt_mul (sq_nonneg x),
      Real.sqrt_sq a.hx.le]
    exact hg
  have he (i : Fin 3) : 1 + Spectral.p hc i = 1 + s + f i := by
    unfold f
    ring
  rw [Spectral.det_C hc, Fin.prod_univ_three, he, he, he]
  refine le_trans (le_of_eq ?_) (cubic_lower hsum ht hg' hm)
  rw [show x^2*S/6 = x^2*(S/6) by ring, Real.sqrt_mul (sq_nonneg x),
    Real.sqrt_sq a.hx.le]
  ring

/-- Equation (product) for any valid scatter bounds, including those
retained in `Traceless.Necessary.toBounds`. The scale z is x². -/
theorem product_of_bounds (hc : C.PosDef) (a : Inputs C x y u β e L T η lam V)
    (b : Bounds C x L M S) (hg : x * √(2*S/3) < 1 + x*L/3) :
    (β-1)*y/x + u*e - y*L +
      u * (L^2/3 + x*L^3/27 - (1+x*L/3)*S/2 - x*S*√(S/6)/3) ≤
    (u*C.det-1)/x^2 := by
  have hlin : ((β-1)*y/x + u*e - y*L) * x^2 = u*(1+x*L)-1 := by
    rw [a.hL, a.hu_eq]
    have hx := a.hx
    field_simp
    ring
  apply (le_div_iff₀ (sq_pos_of_pos a.hx)).mpr
  refine le_trans (le_of_eq ?_)
    (sub_le_sub (mul_le_mul_of_nonneg_left (det_lower hc a b hg) a.hu.le) le_rfl)
  rw [add_mul, hlin]
  ring

/-- Equation (product) with S_* supplied by (scatter). -/
theorem product (hc : C.PosDef) (a : Inputs C x y u β e L T η lam V)
    (hg : x * √(2 * Sstar 3 η lam V L T / 3) < 1 + x*L/3) :
    let S := Sstar 3 η lam V L T
    (β-1)*y/x + u*e - y*L +
      u * (L^2/3 + x*L^3/27 - (1+x*L/3)*S/2 - x*S*√(S/6)/3) ≤
    (u*C.det-1)/x^2 := by
  have b := bounds hc a
  norm_num only [Nat.cast_ofNat] at b
  exact product_of_bounds hc a b hg

end FourProduct
end Segments
