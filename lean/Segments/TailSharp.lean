-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.TailEnvelope
public import Segments.TailLayer

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
open Set MeasureTheory
namespace Cap

/-! Equality in Lemma 3.1 on the Euclidean unit ball. -/

variable {h : ℕ} {c r : ℝ}

/-- Product coordinates with the Euclidean norm used for the example. -/
def tailEuclidean (h : ℕ) : Vec h ≃L[ℝ] EuclideanSpace ℝ (Fin h) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin h => ℝ)).symm

def tailBall (h : ℕ) : Set (Vec h) :=
  tailEuclidean h ⁻¹' Metric.closedBall 0 1

def tailBallChord (h : ℕ) (c : ℝ) (x : Vec h) : ℝ :=
  min c (1 - ‖tailEuclidean h x‖) / m h c

theorem tailBall_mem (x : Vec h) : x ∈ tailBall h ↔ ‖tailEuclidean h x‖ ≤ 1 := by
  simp only [tailBall, mem_preimage, Metric.mem_closedBall, dist_zero_right]

theorem tailBall_body (h : ℕ) : Body (tailBall h) := by
  refine ⟨(tailEuclidean h).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _),
    (convex_closedBall _ _).linear_preimage (tailEuclidean h).toLinearMap, ?_, ?_⟩
  · intro x
    rw [tailBall_mem, tailBall_mem, map_neg, norm_neg]
  · have hopen : IsOpen (tailEuclidean h ⁻¹' Metric.ball 0 1) :=
      Metric.isOpen_ball.preimage (tailEuclidean h).continuous
    exact ⟨0, interior_maximal (Set.preimage_mono Metric.ball_subset_closedBall) hopen
      (by simp)⟩

theorem tailBallChord_continuous (h : ℕ) (c : ℝ) : Continuous (tailBallChord h c) := by
  unfold tailBallChord
  fun_prop

theorem tailBallChord_nonneg (hc : c ∈ Ioc 0 1) (x : Vec h) (hx : x ∈ tailBall h) :
    0 ≤ tailBallChord h c x :=
  div_nonneg (le_min hc.1.le (sub_nonneg.mpr ((tailBall_mem x).mp hx))) (tail_m_pos h hc).le

theorem tailBallChord_zero (h : ℕ) (hc : c ∈ Ioc 0 1) : tailBallChord h c 0 = c / m h c := by
  simp [tailBallChord, min_eq_left hc.2]

theorem tailBallChord_peak (hc : c ∈ Ioc 0 1) (x : Vec h) (_hx : x ∈ tailBall h) :
    tailBallChord h c x ≤ tailBallChord h c 0 := by
  rw [tailBallChord_zero h hc]
  exact div_le_div_of_nonneg_right (min_le_left _ _) (tail_m_pos h hc).le

theorem tailBallChord_concave (h : ℕ) (hc : c ∈ Ioc 0 1) :
    ConcaveOn ℝ (tailBall h) (tailBallChord h c) := by
  have cv := (tailBall_body h).convex
  have cn : ConvexOn ℝ (tailBall h) (fun x => ‖tailEuclidean h x‖) :=
    (convexOn_norm (convex_closedBall _ _)).comp_linearMap (tailEuclidean h).toLinearMap
  have e := ((concaveOn_const c cv).inf ((concaveOn_const (1 : ℝ) cv).sub cn)).smul
    (inv_nonneg.mpr (tail_m_pos h hc).le)
  refine e.congr ?_
  intro x _
  simp [tailBallChord, div_eq_inv_mul]

private theorem euclidean_ball_volume (h : ℕ) (r : ℝ) :
    volume.real (tailEuclidean h ⁻¹' Metric.closedBall 0 r) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin h)) r) := by
  have mp : MeasurePreserving (tailEuclidean h) volume volume :=
    PiLp.volume_preserving_toLp (Fin h)
  rw [measureReal_def, measureReal_def,
    mp.measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]

theorem tailBallChord_survival (h : ℕ) (hc : c ∈ Ioc 0 1)
    (hr : r ∈ Icc 0 (c / m h c)) :
    S (tailBall h) (tailBallChord h c) r = (1 - m h c * r) ^ h := by
  have hm := tail_m_pos h hc
  have hmr := (le_div_iff₀ hm).mp hr.2
  have ht : 0 ≤ 1 - m h c * r := by linarith only [hmr, hc.2]
  have hmr0 := mul_nonneg hm.le hr.1
  have sets : {x ∈ tailBall h | r ≤ tailBallChord h c x} =
      tailEuclidean h ⁻¹' Metric.closedBall 0 (1 - m h c * r) := by
    ext x
    simp only [mem_ofPred_eq, tailBall_mem, tailBallChord, le_div_iff₀ hm, le_min_iff,
      mem_preimage, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨_, _, e⟩
      linarith only [e]
    · intro e
      exact ⟨by linarith only [e, hmr0], hmr, by linarith only [e]⟩
  rw [S, sets, euclidean_ball_volume, Measure.addHaar_real_closedBall' volume _ ht,
    finrank_euclideanSpace_fin, ← euclidean_ball_volume h 1]
  exact mul_div_cancel_right₀ _ (tailBall_body h).vol_pos.ne'

private theorem ball_upper (hc : c ∈ Ioc 0 1) (x : Vec h) (hx : x ∈ tailBall h) :
    tailBallChord h c x ≤ c / m h c :=
  (tailBallChord_peak hc x hx).trans_eq (tailBallChord_zero h hc)

theorem tailBallChord_mean (h : ℕ) (hc : c ∈ Ioc 0 1) :
    avg (tailBall h) (tailBallChord h c) = 1 := by
  have hm := tail_m_pos h hc
  have hu := (div_pos hc.1 hm).le
  rw [← tail_layer_mean (tailBall_body h) (tailBallChord_continuous h c).measurable
    (tailBallChord_nonneg hc) (ball_upper hc) hu]
  have e := tail_line_mass h 0 c hm
  simp only [zero_add, sub_zero, div_self hm.ne'] at e
  rw [← e]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hu]
  exact fun _ hr => tailBallChord_survival h hc hr

theorem tailBallChord_match (h : ℕ) (hc : c ∈ Ioc 0 1) :
    v h c = avg (tailBall h) (fun x => (tailBallChord h c x - 1) ^ 2) := by
  have hm := tail_m_pos h hc
  have hu := (div_pos hc.1 hm).le
  have hQ := tailBall_body h
  have hf := (tailBallChord_continuous h c).measurable
  rw [tail_centered_variance hQ hf (tailBallChord_nonneg hc) (tailBallChord_peak hc)
    (tailBallChord_mean h hc), variance, tailBallChord_mean h hc, one_pow,
    ← tail_layer_sq hQ hf (tailBallChord_nonneg hc) (ball_upper hc) hu]
  have e := tail_line_first h 0 hm hc
  simp only [zero_add, sub_zero, div_self hm.ne', one_pow, mul_zero, mul_one] at e
  have eq : (∫ x in (0 : ℝ)..c / m h c, x * S (tailBall h) (tailBallChord h c) x) =
      ∫ x in (0 : ℝ)..c / m h c, x * (1 - m h c * x) ^ h := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    exact fun x hx => congrArg (x * ·) (tailBallChord_survival h hc hx)
  rw [eq, e, add_sub_cancel_left]

/-- The Euclidean ball realizes equality for h ≥ 2, 0 < c ≤ 1 and 0 ≤ r ≤ 1/3. -/
theorem tail_sharp (hh : 2 ≤ h) (hc : c ∈ Ioc 0 1) (hr : r ∈ Icc (0 : ℝ) (1 / 3)) :
    volume.real {x ∈ tailBall h | tailBallChord h c x ≤ r} / volume.real (tailBall h) =
      1 - (1 - m h c * r) ^ h := by
  have hQ := tailBall_body h
  have hf := (tailBallChord_continuous h c).measurable
  have hz : (0 : Vec h) ∈ tailBall h := by simp [tailBall_mem]
  have H := tail_law hQ hf (tailBallChord_nonneg hc) (tailBallChord_peak hc)
    (tailBallChord_mean h hc)
    (berwald_survival_concave hh hQ (tailBallChord_concave h hc) ⟨0, hz, le_rfl⟩)
  have hr' : r ∈ Ico 0 (tailBallChord h c 0) :=
    ⟨hr.1, by linarith only [hr.2, H.one_le_peak]⟩
  rw [tail_sublevel_eq hQ hf hh H hr', tailBallChord_survival h hc
    ⟨hr.1, hr'.2.le.trans_eq (tailBallChord_zero h hc)⟩]

end Cap
end Segments
