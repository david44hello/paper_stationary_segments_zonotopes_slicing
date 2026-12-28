-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapDefs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Cap

variable {h : ℕ} {c b : ℝ}

theorem continuous_P (h : ℕ) : Continuous (P h) := by
  unfold P
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun c a : ℝ => (1 - c * a) ^ h) (by unfold Function.uncurry; fun_prop) _ _

@[simp] theorem P_zero (h : ℕ) : P h 0 = 1 := by simp [P]

@[simp] theorem P_one (h : ℕ) : P h 1 = 1 / ((h : ℝ) + 1) := by
  simp only [P, one_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ h), integral_pow]
  simp

theorem P_antitone (h : ℕ) : AntitoneOn (P h) (Icc 0 1) := by
  intro b _ c hc hbc
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro a ha
  exact pow_le_pow_left₀ (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hc.2 ha.1).trans (by simpa using ha.2)))
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hbc ha.1) _) _

theorem P_pos (h : ℕ) (hc : c ∈ Icc 0 1) : 0 < P h c := by
  refine lt_of_lt_of_le ?_ (P_antitone h hc (right_mem_Icc.mpr zero_le_one) hc.2)
  rw [P_one]; positivity

theorem P_le_one (h : ℕ) (hc : c ∈ Icc 0 1) : P h c ≤ 1 :=
  (P_antitone h (left_mem_Icc.mpr zero_le_one) hc hc.1).trans_eq (P_zero h)

theorem m_nonneg (h : ℕ) (hc : c ∈ Icc 0 1) : 0 ≤ m h c :=
  mul_nonneg hc.1 (P_pos h hc).le

theorem m_eq (h : ℕ) (c : ℝ) :
    m h c = (1 - (1 - c) ^ (h + 1)) / ((h : ℝ) + 1) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun a => (1 - c * a) ^ (h + 1))
        (-(((h : ℝ) + 1) * c) * (1 - c * x) ^ h) x := by
    intro x _
    convert (((hasDerivAt_id' x).const_mul c).const_sub 1).pow (h+1) using 1
    push_cast
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x => -(((h : ℝ) + 1) * c) * (1 - c * x) ^ h)
    hd (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul, mul_one, mul_zero, sub_zero, one_pow] at e
  rw [m, P, eq_div_iff (by positivity : (h : ℝ) + 1 ≠ 0)]
  linarith

theorem m_mono (h : ℕ) : MonotoneOn (m h) (Icc 0 1) := by
  intro b _ c hc hbc
  rw [m_eq, m_eq]
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hc.2) (sub_le_sub_left hbc 1) _) _) (by positivity)

theorem m_mul_cut (h : ℕ) (hc : c ∈ Icc 0 1) : m h c * (1 / P h c) = c := by
  rw [m, mul_assoc, mul_one_div, div_self (P_pos h hc).ne', mul_one]

theorem base_nonneg (h : ℕ) (hc : c ∈ Icc 0 1) {a : ℝ} (ha : a ≤ 1 / P h c) :
    0 ≤ 1 - m h c * a :=
  sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ha (m_nonneg h hc)).trans
    ((m_mul_cut h hc).le.trans hc.2))

theorem continuousOn_v (h : ℕ) : ContinuousOn (v h) (Icc 0 1) := by
  have hi : Continuous (fun c : ℝ => ∫ a in (0 : ℝ)..1, a * (1 - c * a) ^ h) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun c a : ℝ => a * (1 - c * a) ^ h) (by unfold Function.uncurry; fun_prop) _ _
  exact ((continuousOn_const.div ((continuous_P h).continuousOn.pow 2)
    (fun _ hc => pow_ne_zero 2 (P_pos h hc).ne')).mul hi.continuousOn).sub continuousOn_const

@[simp] theorem v_zero (h : ℕ) : v h 0 = 0 := by
  simp only [v, P_zero, zero_mul, sub_zero, one_pow, mul_one, integral_id]
  norm_num

@[simp] theorem v_one (h : ℕ) : v h 1 = (h : ℝ) / (h + 2) := by
  have e : (∫ a in (0 : ℝ)..1, a * (1 - 1 * a) ^ h) = P h 1 - P (h+1) 1 := by
    unfold P
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply intervalIntegral.integral_congr
    intro a _
    dsimp only
    rw [pow_succ]; ring
  rw [v, e, P_one, P_one]
  push_cast
  rw [show (h : ℝ) + 1 + 1 = h + 2 by ring]
  field_simp
  ring

theorem exists_match (h : ℕ) {w : ℝ} (hw : 0 < w) (hw' : w ≤ (h : ℝ) / (h + 2)) :
    ∃ c ∈ Ioc (0 : ℝ) 1, v h c = w := by
  obtain ⟨c, hc, e⟩ := intermediate_value_Icc zero_le_one (continuousOn_v h)
    (show w ∈ Icc (v h 0) (v h 1) by rw [v_zero, v_one]; exact ⟨hw.le, hw'⟩)
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 ?_, hc.2⟩, e⟩
  rintro rfl
  exact hw.ne (by simpa using e)

end Cap
end Segments
