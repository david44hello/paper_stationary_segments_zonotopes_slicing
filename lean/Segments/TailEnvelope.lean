-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.TailRatio
public import Segments.TailSupport

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
open Set MeasureTheory
namespace Cap

/-! The capped supporting line and its two survival integrals. -/

variable {h : ℕ} {G : ℝ → ℝ} {M w t a b : ℝ}

theorem tail_line_mass (h : ℕ) (a b : ℝ) (ht : 0 < t) :
    (∫ x in a..a + b / t, (1 - t * (x - a)) ^ h) = m h b / t := by
  have e := intervalIntegral.integral_comp_div_add (a := (0 : ℝ)) (b := b)
    (fun x => (1 - t * (x - a)) ^ h) ht.ne' a
  simp only [zero_div, zero_add, smul_eq_mul, add_sub_cancel_right, mul_div_cancel₀ _ ht.ne',
    ← tail_m_integral] at e
  rw [eq_div_iff ht.ne', e, add_comm a, mul_comm]

theorem tail_line_first (h : ℕ) (a : ℝ) (ht : 0 < t) (hb : b ∈ Ioc 0 1) :
    2 * (∫ x in a..a + b / t, x * (1 - t * (x - a)) ^ h) =
      2 * a * (m h b / t) + (1 + v h b) * (m h b / t) ^ 2 := by
  have e := intervalIntegral.integral_comp_div_add (a := (0 : ℝ)) (b := b)
    (fun x => x * (1 - t * (x - a)) ^ h) ht.ne' a
  simp only [zero_div, zero_add, smul_eq_mul, add_sub_cancel_right, mul_div_cancel₀ _ ht.ne',
    add_mul, div_mul_eq_mul_div] at e
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul, ← tail_m_integral,
    add_comm (b / t) a] at e
  have f := tail_second_identity h hb
  generalize (∫ y in (0 : ℝ)..b, y * (1 - y) ^ h) = J at e f
  generalize (∫ x in a..a + b / t, x * (1 - t * (x - a)) ^ h) = I at e ⊢
  field_simp at e ⊢
  linarith only [e, f]

theorem TailLaw.envelope_mean (H : TailLaw h G M w) (ht : 0 < t) (ha : 0 ≤ a)
    (hM : M ≤ a + 1 / t)
    (henv : ∀ x ∈ Icc a (a + 1 / t), G x ≤ (1 - t * (x - a)) ^ h) :
    t * (1 - a) ≤ m h 1 := by
  have low : (∫ x in (0 : ℝ)..a, G x) ≤ ∫ _ in (0 : ℝ)..a, (1 : ℝ) :=
    intervalIntegral.integral_mono_on ha H.anti.intervalIntegrable
      intervalIntegrable_const (fun x hx => (H.anti hx.1).trans_eq H.zero)
  have high := intervalIntegral.integral_mono_on (μ := volume)
    (g := fun x => (1 - t * (x - a)) ^ h)
    (show a ≤ a + 1 / t by simp [ht.le]) H.anti.intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) _ _) henv
  have e := add_le_add low high
  rw [intervalIntegral.integral_add_adjacent_intervals H.anti.intervalIntegrable
    H.anti.intervalIntegrable, H.mean _ hM, tail_line_mass _ _ _ ht,
    intervalIntegral.integral_const, smul_eq_mul] at e
  rw [mul_comm, ← le_div_iff₀ ht]
  linarith only [e]

private theorem TailLaw.weighted (H : TailLaw h G M w) (B U : ℝ) (hU : M ≤ U) :
    (∫ x in (0 : ℝ)..U, (B - x) * G x) = B - (1 + w) / 2 := by
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (H.anti.intervalIntegrable.const_mul B)
    (H.anti.intervalIntegrable.continuousOn_mul (g := fun x => x) continuousOn_id),
    intervalIntegral.integral_const_mul, H.mean _ hU]
  linarith only [H.moment U hU]

private theorem line_weighted (h : ℕ) (a B : ℝ) (ht : 0 < t) (hb : b ∈ Ioc 0 1) :
    (∫ x in a..a + b / t, (B - x) * (1 - t * (x - a)) ^ h) =
      (B - a) * (m h b / t) - (1 + v h b) * (m h b / t) ^ 2 / 2 := by
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, tail_line_mass _ _ _ ht]
  linarith only [tail_line_first h a ht hb]

/-- The survival difference is nonpositive up to the cap endpoint B and
nonnegative after B. Multiplication by B - x gives a one-sided comparison
on both intervals, and mean matching cancels the constant term. -/
theorem TailLaw.single_crossing (H : TailLaw h G M w)
    (ht : 0 < t) (ha : 0 ≤ a) (hb : b ∈ Ioc 0 1)
    (hm : m h b = t * (1 - a))
    (henv : ∀ x ∈ Icc a (a + 1 / t), G x ≤ (1 - t * (x - a)) ^ h) :
    (1 - a) ^ 2 * v h b ≤ w := by
  let B := a + b / t
  let U := max B M
  have hab : a ≤ B := le_add_of_nonneg_right (div_pos hb.1 ht).le
  have hb' : B ≤ a + 1 / t :=
    add_le_add le_rfl (div_le_div_of_nonneg_right hb.2 ht.le)
  have ints (x y : ℝ) : IntervalIntegrable (fun z => (B - z) * G z) volume x y :=
    H.anti.intervalIntegrable.continuousOn_mul (by fun_prop)
  have low : (∫ x in (0 : ℝ)..a, (B - x) * G x) ≤ ∫ x in (0 : ℝ)..a, B - x := by
    refine intervalIntegral.integral_mono_on ha (ints _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro x hx
    exact mul_le_of_le_one_right (sub_nonneg.mpr (hx.2.trans hab)) ((H.anti hx.1).trans_eq H.zero)
  have mid : (∫ x in a..B, (B - x) * G x) ≤
      ∫ x in a..B, (B - x) * (1 - t * (x - a)) ^ h := by
    refine intervalIntegral.integral_mono_on hab (ints _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro x hx
    exact mul_le_mul_of_nonneg_left (henv x ⟨hx.1, hx.2.trans hb'⟩)
      (sub_nonneg.mpr hx.2)
  have high : (∫ x in B..U, (B - x) * G x) ≤ ∫ _ in B..U, (0 : ℝ) := by
    refine intervalIntegral.integral_mono_on (le_max_left _ _) (ints _ _) intervalIntegrable_const ?_
    intro x hx
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.1) (H.nn _)
  have low' : (∫ x in (0 : ℝ)..a, B - x) = B * a - a ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have mid' : (∫ x in a..B, (B - x) * (1 - t * (x - a)) ^ h) =
      (B - a) * (1 - a) - (1 + v h b) * (1 - a) ^ 2 / 2 := by
    rw [show (1 - a) = m h b / t by rw [hm, mul_div_cancel_left₀ _ ht.ne']]
    exact line_weighted h a B ht hb
  have e := add_le_add (add_le_add low mid) high
  rw [intervalIntegral.integral_add_adjacent_intervals (ints _ _) (ints _ _),
      intervalIntegral.integral_add_adjacent_intervals (ints _ _) (ints _ _),
      H.weighted B U (le_max_right _ _), low', mid',
      intervalIntegral.integral_const, smul_zero] at e
  linarith only [e]

theorem TailLaw.envelope_variance (H : TailLaw h G M w)
    (ht : 0 < t) (ha : 0 ≤ a) (ha' : a < 1)
    (hM : M ≤ a + 1 / t)
    (henv : ∀ x ∈ Icc a (a + 1 / t), G x ≤ (1 - t * (x - a)) ^ h) :
    (1 - a) ^ 2 * tailV h (t * (1 - a)) ≤ w := by
  have hm := H.envelope_mean ht ha hM henv
  obtain ⟨b, hb, he⟩ := tail_m_surj_pos h ⟨mul_pos ht (sub_pos.mpr ha'), hm⟩
  rw [← he, tailV_m h ⟨hb.1.le, hb.2⟩]
  exact H.single_crossing ht ha hb he henv

end Cap
end Segments
