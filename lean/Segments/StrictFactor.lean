-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

theorem tent_first_variation_pos {s t : ℝ} (hs : -1 ≤ s) (hst : s < t) (ht : t < 1) :
    0 < (t-s)^2*(1-t)*(s^2+6*s*t-6*s+12*t^2+6*t+1)/(108*(1-s)^2*(1+t)) := by
  have hquad : 0 < s^2 + 6*s*t - 6*s + 12*t^2 + 6*t + 1 := by
    by_cases hsmall : t ≤ (3 : ℝ) / 4
    · have hleft : s - t ≤ 0 := by linarith
      have hright : s + 7*t - 6 ≤ 0 := by linarith
      have hprod : 0 ≤ (s - t) * (s + 7*t - 6) :=
        mul_nonneg_of_nonpos_of_nonpos hleft hright
      nlinarith [sq_nonneg t]
    · have hlarge : (3 : ℝ) / 4 < t := lt_of_not_ge hsmall
      nlinarith [sq_nonneg (s + 3*t - 3), sq_nonneg t]
  have hdiff : 0 < t - s := sub_pos.mpr hst
  have hone_t : 0 < 1 - t := sub_pos.mpr ht
  have hone_s : 0 < 1 - s := by linarith
  have hplus_t : 0 < 1 + t := by linarith
  apply div_pos
  · exact mul_pos (mul_pos (pow_pos hdiff 2) hone_t) hquad
  · exact mul_pos
      (mul_pos (by norm_num : (0 : ℝ) < 108) (pow_pos hone_s 2))
      hplus_t

end Segments
