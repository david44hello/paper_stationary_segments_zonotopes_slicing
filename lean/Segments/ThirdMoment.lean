-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.High

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace High
open Real

/-! A direct moment proof of the high-dimensional scalar implication.
Writing X = R - 1, integrate (X+δ)(X-z/δ)² ≥ 0. This gives
w ≥ z²/δ - δz. Retaining the quadratic term means the coarse estimate
W ≤ z/(1-δ) suffices, without any matched cap. -/

variable {δ n z w W s u t M ell j H₂ J₂ detC : ℝ}

private theorem coarse_upper (hn : 60 ≤ n) (hz : 0 < z)
    (hW : W ≤ z / (1 - D n)) :
    K n * (z/6 + W/3) ≤ 14/5 * z := by
  obtain ⟨hp, hb⟩ := D_bounds hn
  have hd : 0 < 1 - D n := by linarith
  have hK := K_pos (show 0 ≤ n by linarith)
  have hnum : 549/100 * (1 - 2*D n/3) * (1/6 + 1/(3*(1-D n))) ≤ 14/5 := by
    field_simp
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hb)]
  calc
    _ ≤ K n * ((1/6 + 1/(3*(1-D n))) * z) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      calc
        _ ≤ z/6 + (z/(1-D n))/3 := by gcongr
        _ = _ := by field_simp
    _ ≤ 549/100 * (1 - 2*D n/3) * ((1/6 + 1/(3*(1-D n)))*z) := by
      unfold K
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (q_le (by linarith : 0 ≤ n)) (by norm_num)) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hnum hz.le

private theorem third_lower (hp : 0 < δ) (hb : δ ≤ 91/1000)
    (hz : 0 < z) (hz' : z ≤ δ^2) (hl : z^2/δ - δ*z ≤ w)
    (hw : w ≤ 5 * δ^3) : 14/5 * z < A z w - log (1 + 3*z + w) := by
  let v := z^2/δ - δ*z
  let x := 3*z + v
  have hv : 0 ≤ v + δ*z := by unfold v; rw [sub_add_cancel]; positivity
  have hv' : v ≤ 0 := by
    unfold v
    rw [sub_nonpos, div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hz' hz.le]
  have hx : 0 ≤ x := by
    unfold x
    linarith only [hv, mul_nonneg (show 0 ≤ 3 - δ by linarith) hz.le]
  have hx' : x ≤ 3*z := by unfold x; linarith
  have h2 : w ≤ 2 := by
    calc
      _ ≤ 5 * (91/1000 : ℝ)^3 := hw.trans (by gcongr)
      _ ≤ _ := by norm_num
  have hv2 : 10*z^2 ≤ z^2 / δ := by
    rw [le_div_iff₀ hp]
    linarith only [mul_nonneg (show 0 ≤ 1 - 10*δ by linarith) (sq_nonneg z)]
  have hrat : 14/5 * z < (3*z+2*v-x^2/2)/(1+x) := by
    rw [lt_div_iff₀ (by positivity)]
    have hs : x^2 ≤ (3*z)^2 := by gcongr
    have hv3 : 10*z^2 - (91/1000)*z ≤ v := by
      unfold v
      exact sub_le_sub hv2 (mul_le_mul_of_nonneg_right hb hz.le)
    linarith only [hs,hv3,hz,mul_le_mul_of_nonneg_right hx' hz.le, sq_nonneg z]
  refine hrat.trans_le ((correction_lower rfl hx).trans ?_)
  rw [show 1+x = 1+3*z+v by unfold x; ring]
  exact A_sub_log_mono (by rw [add_assoc]; exact add_pos_of_pos_of_nonneg one_pos hx) hl h2

theorem strict_of_third (hn : 60 ≤ n)
    (hz : 0 < z) (hs : 0 ≤ s) (hH : 0 ≤ H₂) (hdet : 0 < detC)
    (hbasic : 1 = s + u * (1 + 3*z + w))
    (ht : t = 1 - u * (1 + z)) (hell : ell = 3*t - M)
    (hM : (1 - D n) * M ≤ s)
    (hfull : H₂ + (2*t - ell)^2 + 4*η n*t^2 ≤ K n * W)
    (htrace : 4*t^2 ≤ n*(K n - n*μ n)*W)
    (hrev : J₂ + η (n-1)*j^2 ≤ K (n-1)*z)
    (hcs : (ell-j)^2 ≤ H₂ * J₂)
    (hlog : ell-H₂/6-(ell-j)/3 ≤ log detC)
    (hz' : z ≤ D n ^ 2) (hf : 1 + 3*(z/D n^2) + w/D n^3 ≤ 6)
    (hw : z^2/D n - D n*z ≤ w) (hw' : W ≤ z / (1-D n)) :
    1 < u * detC := by
  obtain ⟨hp,hb⟩ := D_bounds hn
  obtain ⟨hW,hHu,hJu⟩ := trace_bounds hn hH hfull hrev
  have hup := (log_deficit_le_sqrt hn hz hH hHu hJu hcs hlog).trans
    ((sqrt_error_le hn hz hW).trans (coarse_upper hn hz hw'))
  obtain ⟨ht₁,ht₂⟩ := t_bounds hn hz' hW hw' htrace
  have ht' := ht₁.trans_lt ht₂
  have hu : 0 < u := pos_of_mul_pos_left
    (show 0 < u*(1+z) by linarith only [ht, ht']) (by positivity)
  have hnum : 0 ≤ 2*z+w := by
    linarith only [hw,show 0 ≤ z^2/D n by positivity,
      mul_nonneg (show 0 ≤ 2-D n by linarith) hz.le]
  have hden : 1 ≤ 1+3*z+w := by linarith only [hz, hnum]
  have hst : s ≤ t := by linarith only [hbasic, ht, mul_nonneg hu.le hnum]
  obtain ⟨hw2,hm⟩ := moment_bounds hp hb hz hz' hf
  have hA : A z w ≤ 6 * D n^2 * (1+D n) := by
    unfold A
    rw [div_le_iff₀ (one_pos.trans_le hden)]
    exact (show 3*(2*z+w) ≤ 6 * D n^2 * (1+D n) by linarith only [hm]).trans
      (le_mul_of_one_le_right (by positivity) hden)
  have hlin := linear_log_nonneg hs (hst.trans ht'.le) (linear_coefficient hp hb hA).le
  have hM' : M ≤ s / (1-D n) :=
    (le_div_iff₀ (by linarith)).mpr (by rwa [mul_comm])
  have hlo := (lt_add_of_lt_of_nonneg (third_lower hp hb hz hz' hw hw2) hlin).trans_le
    (lower_decomposition hu (one_pos.trans_le hden) hbasic ht hell hM')
  by_contra! h
  have hle : detC ≤ 1/u := (le_div_iff₀ hu).mpr (by rwa [mul_comm])
  have hlog' := log_le_log hdet hle
  rw [one_div, log_inv] at hlog'
  linarith only [hlo, hup, hlog']

end High
end Segments
