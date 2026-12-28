-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section
namespace Segments
namespace PlanarLoss

set_option autoImplicit false
open MeasureTheory Set

/-! Section 7. The radial density on a planar ray is 2y. The truncated
test is used only on [0,L]. Integrating a completed square leaves a term
linear in the quadratic coefficient K, for subsequent polar averaging. -/

def test (κ L y : ℝ) : ℝ := -κ * (y - L) * (y - 3*L/5)

private theorem test_moment (κ L : ℝ) (n : ℕ) :
    (∫ y in (0:ℝ)..L, 2*y * test κ L y * y^n) =
      (-2*κ) * (L^(n+4) / (n+4:ℝ)) + (16*κ*L/5) * (L^(n+3) / (n+3:ℝ)) +
        (-6*κ*L^2/5) * (L^(n+2) / (n+2:ℝ)) := by
  have e (y : ℝ) : 2*y * test κ L y * y^n =
      (-2*κ) * y^(n+3) + (16*κ*L/5) * y^(n+2) + (-6*κ*L^2/5) * y^(n+1) := by
    unfold test
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  · simp only [Nat.cast_add, Nat.cast_one, zero_pow (Nat.succ_ne_zero _), sub_zero]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- All three pairings in one identity. The linear coefficient drops out. -/
theorem test_pair (κ L A B C : ℝ) :
    (∫ y in (0:ℝ)..L, 2*y * test κ L y * (A + B*y + C*y^2)) =
      -A * κ * L^4 / 30 + C * κ * L^6 / 150 := by
  have e (y : ℝ) : 2*y * test κ L y * (A + B*y + C*y^2) =
      A * (2*y * test κ L y * y^0) + B * (2*y * test κ L y * y^1) +
        C * (2*y * test κ L y * y^2) := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, test_moment, test_moment, test_moment]
  · norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by unfold test; fun_prop) _ _

theorem test_square (κ L : ℝ) :
    (∫ y in (0:ℝ)..L, 2*y * (test κ L y)^2) = κ^2 * L^6 / 75 := by
  have e (y : ℝ) : 2*y * (test κ L y)^2 =
      2*y * test κ L y * (-3*κ*L^2/5 + (8*κ*L/5)*y + (-κ)*y^2) := by
    unfold test
    ring
  simp_rw [e]
  rw [test_pair]
  ring

private theorem secant {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f) (h0 : 0 ≤ f 0)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hy' : 0 < y) :
    x * f y ≤ y * f x := by
  have ha : 0 ≤ 1-x/y := sub_nonneg.mpr ((div_le_one hy').mpr hxy)
  have h := hf.2 (show (0:ℝ) ∈ Icc 0 1 by norm_num) ⟨hy'.le, hy⟩
    ha (div_nonneg hx hy'.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ x hy'.ne'] at h
  have hu : x * f y / y ≤ f x := by
    rw [mul_div_right_comm]
    exact (le_add_of_nonneg_left (mul_nonneg ha h0)).trans h
  simpa only [mul_comm y] using (div_le_iff₀ hy').mp hu

/-- On either side of 3L/5 the concave function can be replaced in
the pairing by the line through the origin and its value there. -/
private theorem test_secant {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f) (h0 : 0 ≤ f 0)
    {κ L y : ℝ} (hk : 0 ≤ κ) (hL : 0 < L) (h1 : L ≤ 1) (hy : y ∈ Icc 0 L) :
    test κ L y * f y ≤ test κ L y * (f (3*L/5) / (3*L/5) * y) := by
  let c := 3*L/5
  have hc : 0 < c := by unfold c; positivity
  have ht : 0 ≤ -κ * (y-L) := mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr hk) (sub_nonpos.mpr hy.2)
  change _ ≤ _ * (f c / c * y)
  rw [div_mul_eq_mul_div]
  rcases le_total y c with h | h
  · apply mul_le_mul_of_nonpos_left _ (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr h))
    rw [div_le_iff₀ hc, mul_comm (f c), mul_comm (f y)]
    exact secant hf h0 hy.1 h (by unfold c; linarith) hc
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg ht (sub_nonneg.mpr h))
    rw [le_div_iff₀ hc, mul_comm (f c), mul_comm (f y)]
    exact secant hf h0 hc.le h (hy.2.trans h1) (hc.trans_le h)

/-- The radial square estimate before averaging over directions.
It gives κ²L⁶/75 at K = κ, with exactly the affine correction for other rays.
Only integrability of the weighted squared error is required. -/
theorem radius_loss {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f) (h0 : 0 ≤ f 0)
    {κ L A : ℝ} (hk : 0 ≤ κ) (hL : 0 < L) (h1 : L ≤ 1)
    (hA : A ≤ -3 * κ * L^2 / 5) (B K : ℝ)
    (hi : IntegrableOn (fun y => 2*y * (A+B*y-K*y^2-f y)^2) (Icc 0 1)) :
    κ * L^6 / 75 * (2*κ-K) ≤ ∫ y in Icc (0:ℝ) 1, 2*y * (A+B*y-K*y^2-f y)^2 := by
  let s := f (3*L/5) / (3*L/5)
  let p (y : ℝ) := 2*y * test κ L y *
    (2*A + 3*κ*L^2/5 + (2*(B-s)-8*κ*L/5)*y + (κ-2*K)*y^2)
  have hp : Continuous p := by unfold p test; fun_prop
  have hs : Icc (0:ℝ) L ⊆ Icc 0 1 := Icc_subset_Icc le_rfl h1
  calc
    _ ≤ ∫ y in Icc (0:ℝ) L, p y := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
      unfold p
      rw [test_pair]
      linarith only [mul_le_mul_of_nonneg_right hA (show 0 ≤ κ*L^4 by positivity)]
    _ ≤ ∫ y in Icc (0:ℝ) L, 2*y * (A+B*y-K*y^2-f y)^2 := by
      apply setIntegral_mono_on (hp.continuousOn.integrableOn_compact isCompact_Icc)
        (hi.mono_set hs) measurableSet_Icc
      intro y hy
      have h := test_secant hf h0 hk hL h1 hy
      change _ ≤ test κ L y * (s*y) at h
      unfold p
      rw [mul_assoc (2*y)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hy.1)
      have he : test κ L y *
          (2*A + 3*κ*L^2/5 + (2*(B-s)-8*κ*L/5)*y + (κ-2*K)*y^2) =
          2 * test κ L y * (A+B*y-K*y^2-s*y) - (test κ L y)^2 := by
        unfold test
        ring
      rw [he]
      linarith only [h, sq_nonneg (A+B*y-K*y^2-f y-test κ L y)]
    _ ≤ _ := by
      apply setIntegral_mono_set hi _ (Filter.Eventually.of_forall fun _ h => hs h)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact mul_nonneg (mul_nonneg (by norm_num) hy.1) (sq_nonneg _)

private theorem avg_quad_ray (M B K C d : ℝ) :
    (∫ y in Icc (0:ℝ) 1, 2*y * (C * (d-2*(M+B*y+K*y^2)))) =
      C * (d-2*M-4*B/3-K) := by
  have e (y : ℝ) : 2*y * (C * (d-2*(M+B*y+K*y^2))) =
      (2*C*(d-2*M)) * y^1 + (-4*C*B) * y^2 + (-4*C*K) * y^3 := by ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  · norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The half-plane condition gives 0 ≤ 2M+B at the endpoint. The exact
mean of Q along this ray then absorbs the K correction before Fubini. -/
theorem radius_compare {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f) (h0 : 0 ≤ f 0)
    {κ L M m B : ℝ} (hk : 0 ≤ κ) (hL : 0 < L) (h1 : L ≤ 1)
    (hA : 2/3+m-M ≤ -3 * κ * L^2 / 5) (hm : 2*m+2*M/3 ≤ κ)
    (hB : 0 ≤ 2*M+B) (K : ℝ)
    (hi : IntegrableOn (fun y => 2*y * (2/3+m-(M+B*y+K*y^2)-f y)^2) (Icc 0 1)) :
    (∫ y in Icc (0:ℝ) 1, 2*y * (κ * L^6 / 75 * (κ+2*m-2*(M+B*y+K*y^2)))) ≤
      ∫ y in Icc (0:ℝ) 1, 2*y * (2/3+m-(M+B*y+K*y^2)-f y)^2 := by
  have e (y : ℝ) : 2/3+m-(M+B*y+K*y^2)-f y =
      (2/3+m-M)+(-B)*y-K*y^2-f y := by ring
  rw [avg_quad_ray]
  simp_rw [e] at hi ⊢
  refine le_trans ?_ (radius_loss hf h0 hk hL h1 hA (-B) K hi)
  exact mul_le_mul_of_nonneg_left (by linarith only [hm,hB]) (by positivity)

end PlanarLoss
end Segments
