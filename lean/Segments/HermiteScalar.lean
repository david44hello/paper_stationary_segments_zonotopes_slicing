-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section
namespace Segments

set_option autoImplicit false

namespace Hermite

-- Scalar derivatives and the logarithmic estimate for Section 6.
open Set
open scoped Topology

/-- Inverse-eigenvalue cost after subtracting the multiple of the H moment. -/
def F (b q : ℝ) : ℝ :=
  q / (1 - q) + Real.log (1 - q) - b * (q / (1 - q)) ^ 2

def F' (b q : ℝ) : ℝ :=
  q / (1 - q) ^ 2 - 2 * b * q / (1 - q) ^ 3

def F'' (b q : ℝ) : ℝ :=
  (1 + q) / (1 - q) ^ 3 - 2 * b * (1 + 2 * q) / (1 - q) ^ 4

def F''' (b q : ℝ) : ℝ :=
  (2 * (2 + q) * (1 - q) - 12 * b * (1 + q)) / (1 - q) ^ 5

variable {q r a b : ℝ}

theorem analyticAt_F (b : ℝ) (hq : q < 1) : AnalyticAt ℝ (F b) q := by
  have hp := sub_pos.mpr hq
  have h := hp.ne'
  unfold F
  fun_prop

theorem hasDerivAt_F (b : ℝ) (hq : q < 1) : HasDerivAt (F b) (F' b q) q := by
  have hp := sub_pos.mpr hq
  have hi := hasDerivAt_id' q
  have hd := hi.const_sub 1
  have hv := hi.div hd hp.ne'
  convert (hv.add (hd.log hp.ne')).sub ((hv.fun_pow 2).const_mul b) using 1
  · rfl
  unfold F'
  norm_num
  field_simp
  ring

theorem hasDerivAt_F' (b : ℝ) (hq : q < 1) : HasDerivAt (F' b) (F'' b q) q := by
  have hp := sub_pos.mpr hq
  have hi := hasDerivAt_id' q
  have hd := hi.const_sub 1
  convert (hi.div (hd.fun_pow 2) (pow_ne_zero _ hp.ne')).sub
    ((hi.const_mul (2 * b)).div (hd.fun_pow 3) (pow_ne_zero _ hp.ne')) using 1
  · rfl
  unfold F''
  norm_num
  field_simp
  ring

theorem hasDerivAt_F'' (b : ℝ) (hq : q < 1) : HasDerivAt (F'' b) (F''' b q) q := by
  have hp := sub_pos.mpr hq
  have hi := hasDerivAt_id' q
  have hd := hi.const_sub 1
  convert ((hi.const_add 1).div (hd.fun_pow 3) (pow_ne_zero _ hp.ne')).sub
    ((((hi.const_mul 2).const_add 1).const_mul (2 * b)).div
      (hd.fun_pow 4) (pow_ne_zero _ hp.ne')) using 1
  · rfl
  unfold F'''
  norm_num
  field_simp
  ring

theorem iteratedDeriv_two_F (b : ℝ) (hq : q < 1) :
    iteratedDeriv 2 (F b) q = F'' b q := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have he : deriv (F b) =ᶠ[𝓝 q] F' b := by
    filter_upwards [gt_mem_nhds hq] with x hx
    exact (hasDerivAt_F b hx).deriv
  exact he.deriv_eq.trans (hasDerivAt_F' b hq).deriv

theorem iteratedDeriv_three_F (b : ℝ) (hq : q < 1) :
    iteratedDeriv 3 (F b) q = F''' b q := by
  rw [iteratedDeriv_succ]
  have he : iteratedDeriv 2 (F b) =ᶠ[𝓝 q] F'' b := by
    filter_upwards [gt_mem_nhds hq] with x hx
    exact iteratedDeriv_two_F b hx
  exact he.deriv_eq.trans (hasDerivAt_F'' b hq).deriv

theorem F_at_r (b r : ℝ) :
    F b r = r / (1 - r) + Real.log (1 - r) - b * (r / (1 - r)) ^ 2 := rfl

theorem F_at_neg (b a : ℝ) :
    F b (-a) = -a / (1 + a) + Real.log (1 + a) - b * (a / (1 + a)) ^ 2 := by
  simp [F, neg_div]

theorem F'_at_neg (b a : ℝ) :
    F' b (-a) = -a / (1 + a) ^ 2 + 2 * b * a / (1 + a) ^ 3 := by
  simp [F', neg_div]

theorem deriv_F_at_neg (b : ℝ) (ha : 0 ≤ a) :
    deriv (F b) (-a) = -a / (1 + a) ^ 2 + 2 * b * a / (1 + a) ^ 3 :=
  (hasDerivAt_F b (show -a < 1 by linarith)).deriv.trans (F'_at_neg b a)

/-- The paper's bound on b makes the third derivative nonnegative on the closed interval. -/
theorem F'''_nonneg (hr : 0 < r) (hr1 : r < 1)
    (hb : b ≤ (2 + r) * (1 - r) ^ 2 / (6 * (1 + r))) (hq : |q| ≤ r) :
    0 ≤ F''' b q := by
  obtain ⟨hl, hu⟩ := abs_le.mp hq
  have hq1 : 0 < 1 + q := by linarith
  have hp : 0 < 1 - q := by linarith
  have he := (le_div_iff₀ (by positivity : 0 < 6 * (1 + r))).mp hb
  have hm : (1 - r) ^ 2 ≤ 1 - q := by nlinarith
  have hc : (2 + r) * (1 + q) ≤ (2 + q) * (1 + r) := by nlinarith
  unfold F'''
  apply div_nonneg _ (by positivity)
  apply sub_nonneg.mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + r)
  calc
    _ = b * (6 * (1 + r)) * (2 * (1 + q)) := by ring
    _ ≤ (2 + r) * (1 - r) ^ 2 * (2 * (1 + q)) := by gcongr
    _ = (2 + r) * (1 + q) * (2 * (1 - r) ^ 2) := by ring
    _ ≤ (2 + q) * (1 + r) * (2 * (1 - q)) := by
      have : 0 < 2 + q := by linarith
      exact mul_le_mul hc (by gcongr) (by positivity) (by positivity)
    _ = _ := by ring

theorem iteratedDeriv_three_F_nonneg (hr : 0 < r) (hr1 : r < 1)
    (hb : b ≤ (2 + r) * (1 - r) ^ 2 / (6 * (1 + r))) (hq : |q| ≤ r) :
    0 ≤ iteratedDeriv 3 (F b) q := by
  rw [iteratedDeriv_three_F b ((abs_le.mp hq).2.trans_lt hr1)]
  exact F'''_nonneg hr hr1 hb hq

private def logGap (r q : ℝ) : ℝ :=
  -Real.log (1 - q) - (q + q ^ 2 / (2 * (1 + r)))

private theorem hasDerivAt_logGap (hr : 0 < r) (hq : q < 1) :
    HasDerivAt (logGap r) (q * (r + q) / ((1 - q) * (1 + r))) q := by
  have hp := sub_pos.mpr hq
  have hi := hasDerivAt_id' q
  convert ((hi.const_sub 1).log hp.ne').neg.sub
    (hi.add ((hi.fun_pow 2).div_const (2 * (1 + r)))) using 1
  · rfl
  norm_num
  field_simp
  ring

/-- The logarithmic cost has a uniform quadratic lower bound on both sides of zero. -/
theorem log_lower (hr : 0 < r) (hr1 : r < 1) (hq : |q| ≤ r) :
    q + q ^ 2 / (2 * (1 + r)) ≤ -Real.log (1 - q) := by
  have hmin : IsMinOn (logGap r) (Icc (-r) r) 0 := by
    apply isMinOn_Icc_of_deriv (hasDerivAt_logGap hr (by linarith : -r < 1)).continuousAt
      (hasDerivAt_logGap hr zero_lt_one).continuousAt (hasDerivAt_logGap hr hr1).continuousAt
    · exact fun _ hx =>
        (hasDerivAt_logGap hr (hx.2.trans zero_lt_one)).differentiableAt.differentiableWithinAt
    · exact fun _ hx =>
        (hasDerivAt_logGap hr (hx.2.trans hr1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hasDerivAt_logGap hr (hx.2.trans zero_lt_one)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.1]))
        (mul_nonneg (by linarith [hx.2]) (by positivity))
    · intro x hx
      rw [(hasDerivAt_logGap hr (hx.2.trans hr1)).deriv]
      have hx0 := hx.1
      have := sub_pos.mpr (hx.2.trans hr1)
      positivity
  have hgap : logGap r 0 ≤ logGap r q := hmin (abs_le.mp hq)
  simpa [logGap, sub_nonneg] using hgap

end Hermite
end Segments
