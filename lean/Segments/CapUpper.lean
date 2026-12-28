-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapMatch

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Cap

variable {h : ℕ} {Q : Set (Vec h)} {f : Vec h → ℝ} {T a b : ℝ}

namespace Profile

/-- Log concavity up to any point where the survival is positive. -/
theorem log_concave (H : Profile Q f) (hh : 0 < h) (hT : 0 < S Q f T) :
    ConcaveOn ℝ (Icc 0 T) (fun x => Real.log (S Q f x)) := by
  have hTf : T ≤ f 0 := by
    by_contra! h
    exact hT.ne' (H.S_vanish h)
  let R := fun x => S Q f x ^ ((h : ℝ)⁻¹)
  have hp (x : ℝ) (hx : x ∈ Icc 0 T) : 0 < R x :=
    Real.rpow_pos_of_pos (hT.trans_le (H.S_antitone hx.2)) _
  have he (x : ℝ) : Real.log (S Q f x) = (h : ℝ) * Real.log (R x) := by
    rw [← Real.log_pow, Real.rpow_inv_natCast_pow (S_nonneg _ _ _) hh.ne']
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy s t hs ht hst
  have hpos : 0 < s • R x + t • R y := by
    simp only [smul_eq_mul]
    have hx' := hp x hx
    have hy' := hp y hy
    rcases hs.eq_or_lt with h0|h0
    · have ht' : 0 < t := by linarith
      positivity
    · positivity
  have hl := strictConcaveOn_log_Ioi.concaveOn.2 (show R x ∈ Ioi (0 : ℝ) from hp x hx)
    (show R y ∈ Ioi (0 : ℝ) from hp y hy) hs ht hst
  have hr : s • R x + t • R y ≤ R (s • x + t • y) := (H.root T hTf).2 hx hy hs ht hst
  have hm := mul_le_mul_of_nonneg_left (hl.trans (Real.log_le_log hpos hr)) (Nat.cast_nonneg h)
  simp only [smul_eq_mul, he] at hm ⊢
  linarith

theorem S_submul (H : Profile Q f) (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    S Q f (a + b) ≤ S Q f a * S Q f b := by
  rcases ha.eq_or_lt with rfl|ha
  · simp [H.S_zero]
  rcases hb.eq_or_lt with rfl|hb
  · simp [H.S_zero]
  rcases (S_nonneg Q f (a + b)).eq_or_lt with he|he
  · rw [← he]
    exact mul_nonneg (S_nonneg _ _ _) (S_nonneg _ _ _)
  have hs := (H.log_concave hh he).neg
  have hs' : 0 < a + b := by positivity
  have aux (x : ℝ) (hx : 0 < x) (hxb : x ≤ a + b) :
      Real.log (S Q f (a + b)) * x ≤ Real.log (S Q f x) * (a + b) := by
    have hm := hs.secant_mono (left_mem_Icc.mpr hs'.le)
      (show x ∈ Icc 0 (a + b) from ⟨hx.le, hxb⟩)
      (right_mem_Icc.mpr hs'.le) hx.ne' hs'.ne' hxb
    simp only [Pi.neg_apply, H.S_zero, Real.log_one, neg_zero, sub_zero] at hm
    linarith [(div_le_div_iff₀ hx hs').mp hm]
  have h1 : a ≤ a + b := by linarith
  have h2 : b ≤ a + b := by linarith
  have hp := he.trans_le (H.S_antitone h1)
  have hq := he.trans_le (H.S_antitone h2)
  rw [← Real.log_le_log_iff he (mul_pos hp hq), Real.log_mul hp.ne' hq.ne']
  apply le_of_mul_le_mul_right _ hs'
  linarith [aux a ha h1, aux b hb h2]

theorem S_triple (H : Profile Q f) (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ T) :
    S Q f (a + b + T) ≤ S Q f a * S Q f b * S Q f T :=
  (H.S_submul hh (add_nonneg ha hb) hc).trans
    (mul_le_mul_of_nonneg_right (H.S_submul hh ha hb) (S_nonneg _ _ _))

/-- Compare the root with the chord to the endpoint of its support. -/
theorem chord_le (H : Profile Q f) (hh : 0 < h) (ha : a ∈ Ioc 0 (f 0)) :
    (1 - a / f 0) ^ h ≤ S Q f a := by
  have h0 := ha.1.trans_le ha.2
  have hs := (H.root (f 0) le_rfl).neg.secant_mono (left_mem_Icc.mpr h0.le)
    (Ioc_subset_Icc_self ha) (right_mem_Icc.mpr h0.le) ha.1.ne' h0.ne' ha.2
  simp only [Pi.neg_apply, H.S_zero, Real.one_rpow, sub_zero] at hs
  have hR := Real.rpow_nonneg (S_nonneg Q f (f 0)) ((h : ℝ)⁻¹)
  have he : 1 - a / f 0 ≤ S Q f a ^ ((h : ℝ)⁻¹) := by
    have hi := (div_le_div_iff₀ ha.1 h0).mp hs
    apply le_of_mul_le_mul_right _ h0
    rw [sub_mul, div_mul_cancel₀ _ h0.ne']
    linarith [mul_nonneg hR ha.1.le]
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one h0).mpr ha.2)) he h
  rwa [Real.rpow_inv_natCast_pow (S_nonneg _ _ _) hh.ne'] at hp

theorem peak_upper (H : Profile Q f) (hh : 0 < h) : f 0 ≤ (h : ℝ) + 1 := by
  rcases H.peak_nonneg.eq_or_lt with he|he
  · rw [← he]; positivity
  have hi : IntegrableOn (S Q f) (Ioc 0 (f 0)) := by
    simpa only [one_mul] using H.int_mul_S (T := f 0) (k := fun _ => 1)
      (integrableOn_const measure_Ioc_lt_top.ne)
  have hs : (∫ a in Ioc 0 (f 0), (1 - a / f 0) ^ h) ≤ 1 := by
    refine LE.le.trans_eq ?_ (H.int_S (T := f 0) le_rfl)
    exact setIntegral_mono_on
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
      hi measurableSet_Ioc (fun _ ha => H.chord_le hh ha)
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (a := (0 : ℝ)) (b := 1) (fun x => (1 - x / f 0) ^ h) (f 0)
  simp only [mul_zero, mul_one, mul_div_cancel_left₀ _ he.ne', smul_eq_mul] at hsub
  have hp : (∫ x in (0 : ℝ)..1, (1 - x) ^ h) = 1 / ((h : ℝ) + 1) := by
    simpa only [P, one_mul] using P_one h
  rw [← intervalIntegral.integral_of_le he.le, ← hsub, hp, ← mul_div_assoc, mul_one,
    div_le_one (by positivity : 0 < (h : ℝ) + 1)] at hs
  exact hs

end Profile
end Cap
end Segments
