-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapLaw

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Cap

variable {h : ℕ} {c a : ℝ} {g : ℝ → ℝ}

/-- Density of the uncapped variable on [0,1]. -/
def density (h : ℕ) (z : ℝ) := (h : ℝ) * (1 - z) ^ (h - 1)

/-- The normalized capped variable as a function of the uncapped one. -/
def Z (h : ℕ) (c z : ℝ) := if z < c then z / m h c else 1 / P h c

theorem m_pos (h : ℕ) (hc : c ∈ Ioc 0 1) : 0 < m h c :=
  mul_pos hc.1 (P_pos h (Ioc_subset_Icc_self hc))

theorem Z_eq_min (h : ℕ) (hc : c ∈ Ioc 0 1) (z : ℝ) :
    Z h c z = min z c / m h c := by
  unfold Z
  split_ifs with hz
  · rw [min_eq_left hz.le]
  rw [min_eq_right (le_of_not_gt hz)]
  exact (eq_div_iff (m_pos h hc).ne').mpr (by
    rw [mul_comm]; exact m_mul_cut h (Ioc_subset_Icc_self hc))

theorem Z_mem (h : ℕ) (hc : c ∈ Icc 0 1) {z : ℝ} (hz : 0 ≤ z) :
    Z h c z ∈ Icc 0 (1 / P h c) := by
  unfold Z
  split_ifs with hzc
  · have hm := m_pos h ⟨hz.trans_lt hzc, hc.2⟩
    refine ⟨div_nonneg hz hm.le, (div_le_iff₀ hm).mpr ?_⟩
    rw [mul_comm, m_mul_cut h hc]
    exact hzc.le
  · exact right_mem_Icc.mpr (cut_pos h hc).le

theorem density_nonneg (h : ℕ) (ha : a ≤ 1) : 0 ≤ density h a :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr ha) _)

theorem integral_density (hh : 0 < h) (c : ℝ) :
    (∫ z in c..1, density h z) = (1 - c) ^ h := by
  have hd : ∀ x ∈ uIcc c 1, HasDerivAt (fun z : ℝ => -((1 - z) ^ h)) (density h x) x := by
    intro x _
    convert (((hasDerivAt_id' x).const_sub 1).pow h).neg using 1
    unfold density
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by unfold density; fun_prop) _ _)]
  simp [hh.ne']

theorem integral_Z_left (h : ℕ) (hc : c ∈ Icc 0 1) (g : ℝ → ℝ) :
    (∫ z in (0 : ℝ)..c, g (Z h c z) * density h z) =
      ∫ a in (0 : ℝ)..(1 / P h c), g a * ((h : ℝ) * m h c * (1 - m h c * a) ^ (h - 1)) := by
  rcases hc.1.eq_or_lt with h0|h0
  · subst c; simp [m]
  have hm := (m_pos h ⟨h0, hc.2⟩).ne'
  have e := intervalIntegral.smul_integral_comp_mul_left
    (a := (0 : ℝ)) (b := 1 / P h c) (fun z => g (Z h c z) * density h z) (m h c)
  rw [mul_zero, m_mul_cut h hc, smul_eq_mul] at e
  rw [← e, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le (cut_pos h hc).le]
  intro a ha
  have hx : m h c * a < c :=
    (mul_lt_mul_of_pos_left ha.2 (m_pos h ⟨h0, hc.2⟩)).trans_eq (m_mul_cut h hc)
  simp only [Z, ite_eq_left hx, mul_div_cancel_left₀ _ hm, density]
  ring

theorem int_Z_left (hc : c ∈ Icc 0 1)
    (hg : IntervalIntegrable g volume 0 (1 / P h c)) :
    IntervalIntegrable (fun z => g (Z h c z) * density h z) volume 0 c := by
  have hs := hg.comp_mul_right (c := (m h c)⁻¹)
  rw [zero_div, div_inv_eq_mul, mul_comm (1 / P h c), m_mul_cut h hc] at hs
  apply IntervalIntegrable.mul_continuousOn _ (by unfold density; fun_prop)
  refine hs.congr_uIoo ?_
  rw [uIoo_of_le hc.1]
  intro z hz
  simp only [Z, ite_eq_left hz.2, div_eq_mul_inv]

theorem int_Z_right (h : ℕ) (hc : c ∈ Icc 0 1) (g : ℝ → ℝ) :
    IntervalIntegrable (fun z => g (Z h c z) * density h z) volume c 1 := by
  have hi : IntervalIntegrable (fun z => g (1 / P h c) * density h z) volume c 1 :=
    Continuous.intervalIntegrable (by unfold density; fun_prop) _ _
  apply hi.congr_uIoo
  rw [uIoo_of_le hc.2]
  intro z hz
  simp only [Z, ite_eq_right hz.1.not_gt]

theorem int_Z (hc : c ∈ Icc 0 1) (hg : IntervalIntegrable g volume 0 (1 / P h c)) :
    IntervalIntegrable (fun z => g (Z h c z) * density h z) volume 0 1 :=
  (int_Z_left hc hg).trans (int_Z_right h hc g)

/-- Use a single underlying probability density for every parameter.
The interval [c,1] gives the entire mass of the atom in the expectation. -/
theorem expect_eq_base (hh : 0 < h) (hc : c ∈ Icc 0 1)
    (hg : IntervalIntegrable g volume 0 (1 / P h c)) :
    expect h c g = ∫ z in (0 : ℝ)..1, g (Z h c z) * density h z := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (int_Z_left hc hg) (int_Z_right h hc g),
    integral_Z_left h hc, expect]
  congr 1
  rw [mul_comm, ← integral_density hh, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hc.2]
  intro z hz
  simp only [Z, ite_eq_right (not_lt.mpr hz.1)]

/-- Actual survival of the normalized capped variable. The threshold may
equal the cutoff, in which case this integral is the mass of the atom. -/
theorem survival_eq_base (hh : 0 < h) (hc : c ∈ Icc 0 1) (ha : 0 ≤ a) :
    survival h c a =
      ∫ z in (0 : ℝ)..1, if a ≤ Z h c z then density h z else 0 := by
  by_cases hap : a ≤ 1 / P h c
  · rw [survival_on h ⟨ha, hap⟩, ← integral_density hh (m h c * a)]
    have hm := m_nonneg h hc
    have he : m h c * a ≤ c := (mul_le_mul_of_nonneg_left hap hm).trans_eq (m_mul_cut h hc)
    have he' : 0 ≤ m h c * a := mul_nonneg hm ha
    rw [intervalIntegral.integral_of_le (he.trans hc.2),
      intervalIntegral.integral_of_le zero_le_one]
    have heq : Ioc 0 (1 : ℝ) ∩ Ioi (m h c * a) = Ioc (m h c * a) 1 := by
      ext z
      exact ⟨fun hz => ⟨hz.2, hz.1.2⟩, fun hz => ⟨⟨he'.trans_lt hz.1, hz.2⟩, hz.1⟩⟩
    rw [← heq, ← setIntegral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc, Measure.ae_ne _ (m h c * a)] with z hz hn
    have hi : m h c * a < z ↔ a ≤ Z h c z := by
      unfold Z
      split_ifs with hzc
      · rw [le_div_iff₀ (m_pos h ⟨hz.1.trans hzc, hc.2⟩), mul_comm a, lt_iff_le_and_ne]
        simp [hn.symm]
      · exact iff_of_true (lt_of_le_of_ne (he.trans (le_of_not_gt hzc)) hn.symm) hap
    simp [indicator, hi]
  rw [survival_off h (lt_of_not_ge hap)]
  symm
  apply intervalIntegral.integral_zero_ae
  filter_upwards with z hz
  rw [uIoc_of_le zero_le_one] at hz
  simp [show ¬a ≤ Z h c z from fun hle => hap (hle.trans (Z_mem h hc hz.1.le).2)]

theorem survival_at_cut (h : ℕ) (hc : c ∈ Icc 0 1) :
    survival h c (1 / P h c) = (1 - c) ^ h := by
  rw [survival_on h (right_mem_Icc.mpr (cut_pos h hc).le), m_mul_cut h hc]

theorem expect_ge (hh : 0 < h) (hc : c ∈ Icc 0 1) (ha : 0 ≤ a) :
    expect h c (fun x => if a ≤ x then 1 else 0) = survival h c a := by
  have hi : IntervalIntegrable (fun x => if a ≤ x then (1 : ℝ) else 0)
      volume 0 (1 / P h c) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (cut_pos h hc).le]
    exact (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).indicator
      (measurableSet_Ici (a := a))
  rw [expect_eq_base hh hc hi, survival_eq_base hh hc ha]
  simp only [ite_mul, one_mul, zero_mul]

/-- In particular the normalized law has a top atom, with the full mass
one when c = 0 and mass zero at c = 1 for positive h. -/
theorem expect_atom (h : ℕ) (hc : c ∈ Icc 0 1) :
    expect h c (fun x => if x = 1 / P h c then 1 else 0) = (1 - c) ^ h := by
  unfold expect
  have he : (∫ x in (0 : ℝ)..(1 / P h c), (if x = 1 / P h c then 1 else 0) *
      ((h : ℝ) * m h c * (1 - m h c * x) ^ (h - 1))) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := 0) (b := 1 / P h c) (μ := volume))
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le (cut_pos h hc).le]
    intro x hx
    simp only [ite_eq_right hx.2.ne, zero_mul]
  rw [he]
  simp

end Cap
end Segments
