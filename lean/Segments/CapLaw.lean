-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapModel

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Cap

variable {h : ℕ} {c T : ℝ} {g k : ℝ → ℝ}

theorem cut_pos (h : ℕ) (hc : c ∈ Icc 0 1) : 0 < 1 / P h c :=
  one_div_pos.mpr (P_pos h hc)

theorem survival_on (h : ℕ) {a : ℝ} (ha : a ∈ Icc 0 (1 / P h c)) :
    survival h c a = (1 - m h c * a) ^ h := indicator_of_mem ha _

theorem survival_off (h : ℕ) {a : ℝ} (ha : 1 / P h c < a) :
    survival h c a = 0 := indicator_of_notMem (fun hx : a ∈ Icc 0 (1 / P h c) => ha.not_ge hx.2) _

theorem survival_nonneg (h : ℕ) (hc : c ∈ Icc 0 1) (a : ℝ) : 0 ≤ survival h c a := by
  by_cases ha : a ∈ Icc 0 (1 / P h c)
  · rw [survival_on h ha]
    exact pow_nonneg (base_nonneg h hc ha.2) _
  · rw [survival, indicator_of_notMem ha]

theorem int_mul_survival (h : ℕ) (c : ℝ) (hk : IntegrableOn k (Ioc 0 T)) :
    IntegrableOn (fun a => k a * survival h c a) (Ioc 0 T) := by
  simp_rw [survival, ← indicator_mul_right]
  exact (hk.mul_continuousOn_of_subset (Continuous.continuousOn (by fun_prop))
    measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self).indicator measurableSet_Icc

theorem integral_survival (h : ℕ) (hc : c ∈ Icc 0 1) (hT : 1 / P h c ≤ T) (k : ℝ → ℝ) :
    (∫ a in Ioc 0 T, k a * survival h c a) =
      ∫ a in (0 : ℝ)..(1 / P h c), k a * (1 - m h c * a) ^ h := by
  simp_rw [survival, ← indicator_mul_right]
  rw [setIntegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (cut_pos h hc).le]
  have e : Ioc 0 T ∩ Icc 0 (1 / P h c) = Ioc 0 (1 / P h c) := by
    ext a
    exact ⟨fun ha => ⟨ha.1.1, ha.2.2⟩,
      fun ha => ⟨⟨ha.1, ha.2.trans hT⟩, ha.1.le, ha.2⟩⟩
  rw [e]

theorem integral_survival_unit (h : ℕ) (hc : c ∈ Icc 0 1) (hT : 1 / P h c ≤ T)
    (k : ℝ → ℝ) :
    (∫ a in Ioc 0 T, k a * survival h c a) =
      1 / P h c * ∫ a in (0 : ℝ)..1, k (a / P h c) * (1 - c * a) ^ h := by
  have hp := (P_pos h hc).ne'
  have he := intervalIntegral.integral_comp_div
    (a := (0 : ℝ)) (b := 1) (fun a => k a * (1 - m h c * a) ^ h) hp
  have ham (a : ℝ) : m h c * (a / P h c) = c * a := by rw [m]; field_simp
  simp only [ham, zero_div, smul_eq_mul] at he
  rw [integral_survival h hc hT, he, ← mul_assoc, one_div, inv_mul_cancel₀ hp, one_mul]

theorem int_survival (h : ℕ) (hc : c ∈ Icc 0 1) (hT : 1 / P h c ≤ T) :
    (∫ a in Ioc 0 T, survival h c a) = 1 := by
  have e := integral_survival_unit h hc hT (fun _ => 1)
  simp only [one_mul] at e
  exact e.trans (one_div_mul_cancel (P_pos h hc).ne')

theorem int_id_survival (h : ℕ) (hc : c ∈ Icc 0 1) (hT : 1 / P h c ≤ T) :
    2 * (∫ a in Ioc 0 T, a * survival h c a) - 1 = v h c := by
  rw [integral_survival_unit h hc hT (fun a => a), v]
  simp_rw [div_mul_eq_mul_div, intervalIntegral.integral_div]
  ring

/-- Integration by parts for the model law. The boundary term at the
cutoff cancels exactly with the mass of the atom. -/
theorem expect_layer (h : ℕ) (hc : c ∈ Icc 0 1) (hT : 1 / P h c ≤ T)
    (hg : ∀ a ∈ Icc 0 T, HasDerivAt g (k a) a) (hk : IntegrableOn k (Ioc 0 T)) :
    expect h c g = g 0 + ∫ a in Ioc 0 T, k a * survival h c a := by
  have hp := (cut_pos h hc).le
  have hu : ∀ a ∈ uIcc 0 (1 / P h c), HasDerivAt g (k a) a := by
    rw [uIcc_of_le hp]
    exact fun a ha => hg a ⟨ha.1, ha.2.trans hT⟩
  have hv : ∀ a ∈ uIcc 0 (1 / P h c), HasDerivAt (fun x => (1 - m h c * x) ^ h)
      (-((h : ℝ) * m h c * (1 - m h c * a) ^ (h - 1))) a := by
    intro a _
    convert (((hasDerivAt_id' a).const_mul (m h c)).const_sub 1).pow h using 1
    ring
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mpr
    (hk.mono_set (Ioc_subset_Ioc_right hT))
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (v' := fun a => -((h : ℝ) * m h c * (1 - m h c * a) ^ (h - 1)))
    hu hv hi (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [mul_neg, intervalIntegral.integral_neg, m_mul_cut h hc, mul_zero, sub_zero,
    one_pow, mul_one] at e
  rw [expect, integral_survival h hc hT]
  linarith

theorem expect_const (h : ℕ) (hc : c ∈ Icc 0 1) (r : ℝ) :
    expect h c (fun _ => r) = r := by
  rw [expect_layer h hc le_rfl (k := fun _ => 0)
    (fun x _ => hasDerivAt_const x r) (integrableOn_const measure_Ioc_lt_top.ne)]
  simp

theorem expect_id (h : ℕ) (hc : c ∈ Icc 0 1) : expect h c (fun a => a) = 1 := by
  rw [expect_layer h hc le_rfl (k := fun _ => 1)
    (fun x _ => hasDerivAt_id' x) (integrableOn_const measure_Ioc_lt_top.ne)]
  simpa only [one_mul, zero_add] using int_survival h hc le_rfl

theorem expect_pow (h : ℕ) (hc : c ∈ Icc 0 1) (i : ℕ) (hi : 1 ≤ i) :
    expect h c (fun a => a ^ i) =
      (i : ℝ) / P h c ^ i * (∫ a in (0 : ℝ)..1, a ^ (i-1) * (1 - c * a) ^ h) := by
  rw [expect_layer h hc le_rfl (k := fun a => (i : ℝ) * a ^ (i-1))
    (fun x _ => hasDerivAt_pow i x)
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self),
    zero_pow (by omega : i ≠ 0), zero_add, integral_survival_unit h hc le_rfl]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_one, div_pow, mul_div_assoc', div_mul_eq_mul_div, mul_assoc,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul, pow_succ]
  ring

theorem expect_sq (h : ℕ) (hc : c ∈ Icc 0 1) :
    expect h c (fun a => a ^ 2) = 1 + v h c := by
  rw [expect_pow h hc 2 (by decide), v]
  norm_num

end Cap
end Segments
