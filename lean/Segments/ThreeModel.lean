-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapMoments
public import Segments.CapMono
public import Segments.InverseModel

@[expose] public section
noncomputable section
namespace Segments
namespace Three

set_option autoImplicit false
open Set MeasureTheory

open Cap

variable {c : ℝ}

/-- In dimension two the survival moments have a three-term expression. -/
private theorem survival_integral (c : ℝ) (k : ℕ) :
    (∫ x in (0 : ℝ)..1, x^k * (1-c*x)^2) =
      1 / ((k:ℝ)+1) - 2*c / (k+2 : ℝ) + c^2 / (k+3 : ℝ) := by
  have expn : (fun x : ℝ => x^k * (1-c*x)^2) =
      fun x => x^k - 2*c*x^(k+1) + c^2*x^(k+2) := by
    funext x
    rw [pow_add x k 2, pow_succ]
    ring
  rw [expn, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  ring

theorem P_eq (c : ℝ) : P 2 c = 1-c+c^2/3 := by
  have h := survival_integral c 0
  norm_num at h
  unfold P
  rw [h]

theorem variance_eq (c : ℝ) :
    v 2 c = (1 - 4*c/3 + c^2/2)/(P 2 c)^2 - 1 := by
  have h := survival_integral c 1
  norm_num at h
  unfold v
  rw [h]
  ring

private theorem cube_eq (hc : c ∈ Icc 0 1) :
    expect 2 c (fun x => x^3) = (1-3*c/2+3*c^2/5)/(P 2 c)^3 := by
  rw [expect_pow 2 hc 3 (by decide), survival_integral]
  norm_num
  ring

private theorem expect_poly (hc : c ∈ Icc 0 1) (a b e g : ℝ) :
    expect 2 c (fun x => a*x^3 - b*x^2 - e*x - g) =
      a * expect 2 c (fun x => x^3) - b * (1+v 2 c) - e - g := by
  rw [expect_sub 2 c (φ := fun x => a*x^3 - b*x^2 - e*x) (ψ := fun _ => g)
      (by fun_prop) (by fun_prop),
    expect_sub 2 c (φ := fun x => a*x^3 - b*x^2) (ψ := fun x => e*x)
      (by fun_prop) (by fun_prop),
    expect_sub 2 c (φ := fun x => a*x^3) (ψ := fun x => b*x^2)
      (by fun_prop) (by fun_prop),
    expect_const_mul 2 c a (fun x => x^3), expect_const_mul 2 c b (fun x => x^2),
    expect_const_mul 2 c e (fun x => x), expect_id 2 hc, expect_const 2 hc, expect_sq 2 hc,
    mul_one]

private theorem central_cube (hc : c ∈ Icc 0 1) :
    expect 2 c (fun x => (x-1)^3) = expect 2 c (fun x => x^3) - 3*(1+v 2 c) + 2 := by
  rw [show (fun x : ℝ => (x-1)^3) = (fun x => 1*x^3 - 3*x^2 - (-3)*x - 1) by
    funext x; ring, expect_poly hc]
  ring

/-- The polynomial identity in the determinant estimates of Section 7. -/
theorem model_polynomial (hc : c ∈ Icc 0 1) :
    3240 * (P 2 c)^4 * (expect 2 c (fun x => (x-1)^3) + 3*v 2 c/4 - (v 2 c)^2) =
      c^2 * (13 + 78*(1-c) + 273*(1-c)^2 + 310*(1-c)^3 + 165*(1-c)^4 +
        60*(1-c)^5 + 10*(1-c)^6) := by
  have hp := P_pos 2 hc
  rw [central_cube hc, cube_eq hc, variance_eq]
  field_simp
  rw [P_eq]
  ring

theorem model_second (hc : c ∈ Icc 0 1) :
    F 2 c (1/3) (2/3) 2 = 1 + (2/3)^2*v 2 c := by
  unfold F
  rw [show (fun x : ℝ => (1/3+2/3*x)^(2:ℤ)) =
    (fun x => 0*x^3 - (-4/9)*x^2 - (-4/9)*x - (-1/9)) by
      funext x; norm_num; ring, expect_poly hc]
  ring

theorem model_difference (hc : c ∈ Icc 0 1) :
    F 2 c (1/3) (2/3) 3 - F 2 c (1/3) (2/3) 2 =
      2*((2/3)^2*v 2 c) + (2/3)^3 * expect 2 c (fun x => (x-1)^3) := by
  rw [model_second hc, central_cube hc]
  unfold F
  rw [show (fun x : ℝ => (1/3+2/3*x)^(3:ℤ)) =
    (fun x => (8/27)*x^3 - (-4/9)*x^2 - (-2/9)*x - (-1/27)) by
      funext x; norm_num; ring, expect_poly hc]
  ring

theorem model_estimate (hc : c ∈ Icc 0 1) {z : ℝ} (hz : z = (2/3)^2*v 2 c) :
    3/2*z*(1+z) ≤ F 2 c (1/3) (2/3) 3 - F 2 c (1/3) (2/3) 2 := by
  have hp := P_pos 2 hc
  have hq : 0 ≤ 1-c := sub_nonneg.mpr hc.2
  have he : 0 ≤ expect 2 c (fun x => (x-1)^3) + 3*v 2 c/4 - (v 2 c)^2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 3240*(P 2 c)^4 by positivity)
    rw [model_polynomial hc]
    positivity
  rw [hz, model_difference hc]
  linarith only [he]

/-- Rational upper estimate for the reciprocal at the full cap. -/
theorem reciprocal_endpoint :
    F 2 1 (1/3) (2/3) (-1) - 1 < 3/10 := by
  have he := F_neg_one_sub_one_le_W12Rat 2 (p := 1/3) (c := 1) (d := 1/3) (D := 2/3)
    (by norm_num [P_eq]) (by norm_num) (by norm_num) (by norm_num)
  have hn : W12Rat 2 (1/3) 1 (1/3) (2/3) < 3/10 := by
    norm_num [W12Rat, W12OfP, inverseRHS, inverseBracket, atanh12, Finset.sum_range_succ]
  push_cast at he
  have hreal : (W12Rat 2 (1/3) 1 (1/3) (2/3) : ℝ) < ((3/10 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hn
  push_cast at hreal
  exact he.trans_lt hreal

theorem reciprocal_model (hc : c ∈ Icc 0 1) :
    F 2 c (1/3) (2/3) (-1) - 1 < 3/10 := by
  exact lt_of_le_of_lt (sub_le_sub_right
    (F_mono (h := 2) (by decide) (d := 1/3) (D := 2/3) (by norm_num)
      (by norm_num) (-1) hc (by norm_num : (1 : ℝ) ∈ Icc 0 1) hc.2) 1) reciprocal_endpoint

end Three
end Segments
