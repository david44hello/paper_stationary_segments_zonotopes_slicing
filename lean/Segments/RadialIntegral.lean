-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section
namespace Segments
namespace Radial

set_option autoImplicit false
open Set MeasureTheory Metric

/-! Polar integration of comparisons on rays. Keeping the indicator inside the
polar integral avoids any regularity assumption on a choice of ray lengths. -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E}

/-- A compact convex set through the origin cuts every nonzero ray in a closed interval. -/
theorem exists_ray_interval (hc : IsCompact Q) (hv : Convex ℝ Q) (h0 : 0 ∈ Q)
    {θ : E} (hne : θ ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ t ∈ Icc 0 L, t • θ ∈ Q) ∧ (∀ t : ℝ, t • θ ∈ Q → t ≤ L) := by
  let S := (fun t : ℝ => t • θ) ⁻¹' Q
  have hs : IsCompact S := (isClosedEmbedding_smul_left hne).isCompact_preimage hc
  have hv' : Convex ℝ S := hv.linear_preimage (LinearMap.toSpanSingleton ℝ E θ)
  have hz : (0 : ℝ) ∈ S := by simpa [S] using h0
  obtain ⟨L, hL, hmax⟩ := hs.exists_isGreatest ⟨0, hz⟩
  exact ⟨L, hmax hz, fun _ ht => hv'.ordConnected.out hz hL ht, fun _ ht => hmax ht⟩

/-- The radial measure in Mathlib's polar decomposition carries the usual power weight. -/
private theorem integral_radius (n : ℕ) (f : ℝ → ℝ) :
    (∫ t : Ioi (0 : ℝ), f t ∂Measure.volumeIoiPow n) =
      ∫ t in Ioi (0 : ℝ), t^n * f t := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun t => Real.toNNReal (t^n) • f t)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.mp ht).le _), smul_eq_mul]
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal

private theorem integral_radius_indicator (n : ℕ) (f : E → ℝ) {θ : E} {L : ℝ}
    (hin : ∀ t ∈ Icc 0 L, t • θ ∈ Q) (hmax : ∀ t : ℝ, t • θ ∈ Q → t ≤ L) :
    (∫ t : Ioi (0 : ℝ), Q.indicator f (t.val • θ) ∂Measure.volumeIoiPow n) =
      ∫ t in Icc 0 L, t^n * f (t • θ) := by
  rw [integral_radius n (fun t => Q.indicator f (t • θ)), integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ t in Ioi (0 : ℝ), (Iic L).indicator (fun x => x^n * f (x • θ)) t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      by_cases h : t ≤ L
      · rw [indicator_of_mem (hin t ⟨(mem_Ioi.mp ht).le, h⟩), indicator_of_mem (mem_Iic.mpr h)]
      · rw [indicator_of_notMem (mt (hmax t) h), indicator_of_notMem (mt mem_Iic.mp h), mul_zero]
    _ = _ := by rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]

end Geometry

section Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Q : Set E} {f g : E → ℝ}

private def polar (f : E → ℝ) (z : sphere (0 : E) 1 × Ioi (0 : ℝ)) : ℝ :=
  f ((homeomorphUnitSphereProd E).symm z).val

private theorem polar_integrable (hf : Integrable f μ) :
    Integrable (polar f) (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  rw [← μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _)]
  have h : IntegrableOn f ({0}ᶜ : Set E) μ := hf.integrableOn
  rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl] at h
  simpa only [Function.comp_def, polar, Homeomorph.symm_apply_apply] using h

variable [Nontrivial E]

private theorem integral_polar (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∫ θ, ∫ t, polar f (θ, t)
      ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) ∂μ.toSphere := by
  rw [← integral_prod _ (polar_integrable hf),
    ← μ.measurePreserving_homeomorphUnitSphereProd.integral_comp (Homeomorph.measurableEmbedding _)]
  simp only [polar, Homeomorph.symm_apply_apply,
    integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]

/-- Integrate a comparison on the rays of a compact convex set containing the origin.
Only integrability on the body is required. Fubini supplies integrability of the
angular integrals, and the lengths are chosen separately for each direction. -/
theorem setIntegral_le_of_ray (hc : IsCompact Q) (hv : Convex ℝ Q) (h0 : 0 ∈ Q)
    (hf : IntegrableOn f Q μ) (hg : IntegrableOn g Q μ)
    (hray : ∀ θ ∈ sphere (0 : E) 1, ∀ L : ℝ, 0 ≤ L → (∀ t ∈ Icc 0 L, t • θ ∈ Q) →
      (∫ t in Icc 0 L, t^(Module.finrank ℝ E - 1) * f (t • θ)) ≤
        ∫ t in Icc 0 L, t^(Module.finrank ℝ E - 1) * g (t • θ)) :
    (∫ x in Q, f x ∂μ) ≤ ∫ x in Q, g x ∂μ := by
  have hf' := (integrable_indicator_iff hc.measurableSet).mpr hf
  have hg' := (integrable_indicator_iff hc.measurableSet).mpr hg
  rw [← integral_indicator hc.measurableSet, ← integral_indicator hc.measurableSet,
    integral_polar hf', integral_polar hg']
  refine integral_mono (polar_integrable hf').integral_prod_left
    (polar_integrable hg').integral_prod_left ?_
  intro θ
  obtain ⟨L, hL, hin, hmax⟩ :=
    exists_ray_interval hc hv h0 (ne_zero_of_mem_unit_sphere θ)
  simp only [polar, homeomorphUnitSphereProd_symm_apply_coe]
  rw [integral_radius_indicator _ f hin hmax, integral_radius_indicator _ g hin hmax]
  exact hray θ.val θ.property L hL hin

end Polar

/-- Ray comparison for the uniform mean on a symmetric body in the base dimension. -/
theorem avg_le_of_ray {h : ℕ} {Q : Set (Vec h)} {f g : Vec h → ℝ}
    (hh : 1 ≤ h) (hQ : Body Q) (hf : IntegrableOn f Q) (hg : IntegrableOn g Q)
    (hray : ∀ θ ∈ sphere (0 : Vec h) 1, ∀ L : ℝ, 0 ≤ L → (∀ t ∈ Icc 0 L, t • θ ∈ Q) →
      (∫ t in Icc 0 L, t^(h-1) * f (t • θ)) ≤ ∫ t in Icc 0 L, t^(h-1) * g (t • θ)) :
    avg Q f ≤ avg Q g := by
  have : NeZero h := ⟨by omega⟩
  obtain ⟨x, hx⟩ := hQ.full
  have hx' := interior_subset hx
  have h0 : (0 : Vec h) ∈ Q := by
    simpa only [midpoint_neg_self] using hQ.convex.midpoint_mem ((hQ.symm _).mp hx') hx'
  refine div_le_div_of_nonneg_right
    (setIntegral_le_of_ray hQ.compact hQ.convex h0 hf hg ?_) measureReal_nonneg
  simpa only [Vec, Module.finrank_pi, Fintype.card_fin] using hray

end Radial
end Segments
