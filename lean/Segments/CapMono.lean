-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapCost
public import Segments.CapBase

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Cap

variable {h : ℕ} {b c d D B : ℝ} {g : ℝ → ℝ}

theorem P_strictAnti (hh : 0 < h) : StrictAntiOn (P h) (Icc 0 1) := by
  intro b _ c hc hbc
  have he (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1) : (1 - c * a) ^ h < (1 - b * a) ^ h := by
    have hu : c * a ≤ 1 := (mul_le_mul_of_nonneg_right hc.2 ha.1.le).trans (by simpa using ha.2)
    exact pow_lt_pow_left₀ (sub_lt_sub_left (mul_lt_mul_of_pos_right hbc ha.1) _)
      (sub_nonneg.mpr hu) hh.ne'
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (by fun_prop) (by fun_prop) (fun x hx => (he x hx).le)
    ⟨1, right_mem_Icc.mpr zero_le_one, he 1 (right_mem_Ioc.mpr zero_lt_one)⟩

theorem m_strictMono (h : ℕ) : StrictMonoOn (m h) (Icc 0 1) := by
  intro b _ c hc hbc
  rw [m_eq, m_eq]
  exact div_lt_div_of_pos_right (sub_lt_sub_left
    (pow_lt_pow_left₀ (sub_lt_sub_left hbc 1) (sub_nonneg.mpr hc.2) (Nat.succ_ne_zero h)) _)
    (by positivity)

theorem cut_mono (h : ℕ) : MonotoneOn (fun c => 1 / P h c) (Icc 0 1) :=
  fun _ hb _ hc hbc => one_div_le_one_div_of_le (P_pos h hc) (P_antitone h hb hc hbc)

theorem survival_le_common (h : ℕ) (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1)
    (hbc : b ≤ c) {x : ℝ} (hx : x ∈ Icc 0 (1 / P h b)) :
    survival h c x ≤ survival h b x := by
  have hu := hx.2.trans (cut_mono h hb hc hbc)
  rw [survival_on h ⟨hx.1, hu⟩, survival_on h hx]
  exact pow_le_pow_left₀ (base_nonneg h hc hu)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (m_mono h hb hc hbc) hx.1) _) _

/-- Subtract a supporting slope at B. The tilted function decreases to B
and has a global minimum there. No differentiability is needed. -/
private theorem supporting_slope (hg : ConvexOn ℝ (Ici 0) g) (hB : 0 < B) :
    ∃ p : ℝ, ∀ x y : ℝ, 0 ≤ y → ((y ≤ x ∧ x < B) ∨ x = B) →
      g x - p * x ≤ g y - p * y := by
  let A := (fun x => (g B - g x) / (B - x)) '' Ico 0 B
  have hn : A.Nonempty := ⟨_, 0, left_mem_Ico.mpr hB, rfl⟩
  have hr (y : ℝ) (hy : B < y) : (g y - g B) / (y - B) ∈ upperBounds A := by
    rintro _ ⟨x, hx, rfl⟩
    exact hg.slope_mono_adjacent hx.1 (hB.trans hy).le hx.2 hy
  have hb : BddAbove A := ⟨_, hr (B + 1) (lt_add_one _)⟩
  have hl (x : ℝ) (hx : 0 ≤ x) (hxB : x < B) :
      (g B - g x) / (B - x) ≤ sSup A := le_csSup hb ⟨x, ⟨hx, hxB⟩, rfl⟩
  refine ⟨sSup A, ?_⟩
  intro x y hy hxy
  rcases hxy with ⟨hyx, hxB⟩|rfl
  · rcases hyx.eq_or_lt with rfl|hlt
    · exact le_rfl
    have hs := (hg.slope_mono_adjacent (show y ∈ Ici (0 : ℝ) from hy) hB.le hlt hxB).trans
      (hl x (hy.trans hyx) hxB)
    linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hs]
  · rcases lt_trichotomy y x with h|rfl|h
    · linarith [(div_le_iff₀ (sub_pos.mpr h)).mp (hl y hy h)]
    · exact le_rfl
    · linarith [(le_div_iff₀ (sub_pos.mpr h)).mp (csSup_le hn (hr y h))]

private theorem coupled (h : ℕ) (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1)
    (hbc : b ≤ c) {z : ℝ} (hz : 0 ≤ z) :
    (Z h c z ≤ Z h b z ∧ Z h b z < 1 / P h b) ∨ Z h b z = 1 / P h b := by
  rcases lt_or_ge z b with hzb|hzb
  · left
    have hp := m_pos h ⟨hz.trans_lt hzb, hb.2⟩
    simp only [Z, ite_eq_left hzb, ite_eq_left (hzb.trans_le hbc)]
    exact ⟨div_le_div_of_nonneg_left hz hp (m_mono h hb hc hbc),
      (div_lt_iff₀ hp).mpr (by rw [mul_comm, m_mul_cut h hb]; exact hzb)⟩
  · right; simp [Z, not_lt.mpr hzb]

private theorem tilted_expect (hh : 0 < h) (hc : c ∈ Icc 0 1)
    (hg : ConvexOn ℝ (Ici 0) g) (p : ℝ) :
    IntervalIntegrable (fun z => (g (Z h c z) - p * Z h c z) * density h z) volume 0 1 ∧
    (∫ z in (0 : ℝ)..1, (g (Z h c z) - p * Z h c z) * density h z) = expect h c g - p := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (cut_pos h hc).le).mpr
    (int_of_convex hg (cut_pos h hc).le)
  have hj : IntervalIntegrable (fun x : ℝ => x) volume 0 (1 / P h c) :=
    continuous_id.intervalIntegrable _ _
  have hu := int_Z hc hi
  have hv := int_Z hc hj
  simp only [sub_mul, mul_assoc]
  refine ⟨hu.sub (hv.const_mul p), ?_⟩
  rw [intervalIntegral.integral_sub hu (hv.const_mul p), intervalIntegral.integral_const_mul,
    ← expect_eq_base hh hc hi, ← expect_eq_base hh hc hj, expect_id h hc, mul_one]

/-- Convex order of the normalized capped variables, including c = 0. -/
theorem expect_mono (hh : 0 < h) (hg : ConvexOn ℝ (Ici 0) g) :
    MonotoneOn (fun c => expect h c g) (Icc 0 1) := by
  intro b hb c hc hbc
  obtain ⟨p, hp⟩ := supporting_slope hg (cut_pos h hb)
  obtain ⟨hi, he⟩ := tilted_expect hh hb hg p
  obtain ⟨hj, he'⟩ := tilted_expect hh hc hg p
  have hm : expect h b g - p ≤ expect h c g - p := by
    rw [← he, ← he']
    apply intervalIntegral.integral_mono_on zero_le_one hi hj
    intro z hz
    exact mul_le_mul_of_nonneg_right
      (hp _ _ (Z_mem h hc hz.1).1 (coupled h hb hc hbc hz.1)) (density_nonneg h hz.2)
  change expect h b g ≤ expect h c g
  linarith

theorem v_mono (hh : 0 < h) : MonotoneOn (v h) (Icc 0 1) := by
  intro b hb c hc hbc
  have he := expect_mono hh (convexOn_pow 2) hb hc hbc
  simpa only [expect_sq h hb, expect_sq h hc, add_le_add_iff_left] using he

/-- Monotonicity for every integer power, including the reciprocal. -/
theorem F_mono (hh : 0 < h) (hd : 0 < d) (hD : 0 ≤ D) (i : ℤ) :
    MonotoneOn (fun c => F h c d D i) (Icc 0 1) :=
  expect_mono hh (convex_affine hD
    ((convexOn_zpow i).subset (Ici_subset_Ioi.mpr hd) (convex_Ici _)))

theorem convex_cube_sub_sq (hd : 1 / 3 ≤ d) :
    ConvexOn ℝ (Ici d) (fun x : ℝ => x ^ 3 - x ^ 2) := by
  have he (a b : ℝ) (hab : a < b) :
      (b ^ 3 - b ^ 2 - (a ^ 3 - a ^ 2)) / (b - a) =
        a ^ 2 + b ^ 2 + a * b - (a + b) := by
    rw [div_eq_iff (sub_pos.mpr hab).ne']
    ring
  apply convexOn_of_slope_mono_adjacent (convex_Ici _)
  intro x y z hx _ hxy hyz
  rw [he _ _ hxy, he _ _ hyz]
  change d ≤ x at hx
  nlinarith [mul_nonneg (sub_pos.mpr (hxy.trans hyz)).le
    (show 0 ≤ x + y + z - 1 by linarith)]

theorem F3_sub_F2_mono (hh : 0 < h) (hd : 1 / 3 ≤ d) (hD : 0 ≤ D) :
    MonotoneOn (fun c => F h c d D 3 - F h c d D 2) (Icc 0 1) := by
  have he (c : ℝ) : F h c d D 3 - F h c d D 2 =
      expect h c (fun x => (d + D * x) ^ 3 - (d + D * x) ^ 2) := by
    rw [expect_sub h c (φ := fun x => (d + D * x) ^ 3) (ψ := fun x => (d + D * x) ^ 2)
      (by fun_prop) (by fun_prop)]
    simp [F]
  simp_rw [he]
  exact expect_mono hh (convex_affine hD (convex_cube_sub_sq hd))

end Cap
end Segments
