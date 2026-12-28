-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Uniform

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Pointwise Topology
namespace Segments
set_option autoImplicit false

namespace GammaDilation

variable {n d : ℕ} {K : Set (Vec n)} {c : ℝ}

/-- Symmetry puts the midpoint of a pair of opposite interior points at the origin. -/
theorem origin (hK : Body K) : K ∈ 𝓝 0 := by
  obtain ⟨x, hx⟩ := hK.full
  have hn : -x ∈ interior K := by
    have he : (fun z : Vec n => -z) ⁻¹' K = K := Set.ext fun z => (hK.symm z).symm
    rw [mem_interior_iff_mem_nhds, ← he]
    apply continuous_neg.continuousAt.preimage_mem_nhds
    simpa using mem_interior_iff_mem_nhds.mp hx
  rw [← mem_interior_iff_mem_nhds, ← midpoint_self_neg ℝ x]
  exact hK.convex.interior.midpoint_mem hx hn

private theorem sublevel (hK : Body K) (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    {x | c * gauge K x ≤ t} = (t / c) • K := by
  have hr := div_pos ht hc
  ext x
  have hm (y : Vec n) : gauge K y ≤ 1 ↔ y ∈ K := by
    rw [gauge_le_one_iff_mem_closure hK.convex (origin hK), hK.compact.isClosed.closure_eq]
  rw [mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem₀ hr.ne', ← hm,
    gauge_smul_of_nonneg (inv_nonneg.mpr hr.le), smul_eq_mul, inv_mul_le_iff₀ hr,
    mul_one, le_div_iff₀ hc, mul_comm (gauge K x)]

/-- Euler's integral at positive integers. -/
private theorem euler (k : ℕ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ k) = (k.factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity), add_sub_cancel_right]
  simp_rw [Real.rpow_natCast]

private def layer (K : Set (Vec n)) (c : ℝ) (P : Vec n → ℝ) (t : ℝ) (x : Vec n) : ℝ :=
  if c * gauge K x ≤ t then Real.exp (-t) * P x else 0

/-- The Jacobian from the dilated body contributes the power n. -/
private theorem layer_dilate (hK : Body K) (hc : 0 < c)
    (P : Vec n → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x, layer K c P t x) =
      Real.exp (-t) * ((t / c) ^ n * ∫ x in K, P ((t / c) • x)) := by
  have hr := div_pos ht hc
  have h := Measure.setIntegral_comp_smul_of_pos volume P K hr
  have hd : Module.finrank ℝ (Vec n) = n := by simp [Vec]
  rw [hd, smul_eq_mul] at h
  change (∫ x, {y | c * gauge K y ≤ t}.indicator (fun y => Real.exp (-t) * P y) x) = _
  rw [sublevel hK hc ht, integral_indicator (hK.compact.smul _).measurableSet,
    integral_const_mul, h, ← mul_assoc ((t / c) ^ n), mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),
    one_mul]

private theorem layer_space (hK : Body K) (hc : 0 < c)
    (P : Vec n → ℝ) (hom : ∀ r : ℝ, 0 < r → ∀ x, P (r • x) = r ^ d * P x)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, layer K c P t x) =
      Real.exp (-t) * t ^ (n + d) * ((∫ x in K, P x) / c ^ (n + d)) := by
  rw [layer_dilate hK hc P ht, funext (hom _ (div_pos ht hc)), integral_const_mul,
    pow_add, div_pow, div_pow]
  ring

private theorem layer_time (K : Set (Vec n)) (hc : 0 < c) (P : Vec n → ℝ) (x : Vec n) :
    (∫ t in Ioi (0 : ℝ), layer K c P t x) = P x * Real.exp (-(c * gauge K x)) := by
  have h₀ : 0 ≤ c * gauge K x := mul_nonneg hc.le (gauge_nonneg _)
  change (∫ t in Ioi (0 : ℝ), (Ici (c * gauge K x)).indicator
    (fun r => Real.exp (-r) * P x) t) = _
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi h₀),
    integral_mul_const, integral_exp_neg_Ioi, mul_comm]

/-- Absolute integrability follows by first integrating over the compact dilates.
For the absolute value this leaves a constant times the Euler integrand. -/
private theorem layer_integrable (hK : Body K) (hc : 0 < c)
    (P : Vec n → ℝ) (hP : Continuous P)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, P (r • x) = r ^ d * P x) :
    Integrable (Function.uncurry (layer K c P))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Measurable (Function.uncurry (layer K c P)) := by
    have hg := continuous_gauge hK.convex (origin hK)
    exact Measurable.ite
      (measurableSet_le (measurable_const.mul (hg.measurable.comp measurable_snd)) measurable_fst)
      (measurable_fst.neg.exp.mul (hP.measurable.comp measurable_snd)) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change Integrable ({x | c * gauge K x ≤ t}.indicator (fun x => Real.exp (-t) * P x))
    rw [sublevel hK hc ht, integrable_indicator_iff (hK.compact.smul _).measurableSet]
    exact (continuous_const.mul hP).continuousOn.integrableOn_compact (hK.compact.smul _)
  · have ha (r : ℝ) (hr : 0 < r) (x : Vec n) : |P (r • x)| = r ^ d * |P x| := by
      rw [hom r hr, abs_mul, abs_of_pos (pow_pos hr _)]
    have he : Integrable (fun t : ℝ => Real.exp (-t) * t ^ (n + d))
        (volume.restrict (Ioi 0)) :=
      Integrable.of_integral_ne_zero ((euler (n + d)).trans_ne (by positivity))
    apply (he.mul_const ((∫ x in K, |P x|) / c ^ (n + d))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← layer_space hK hc (fun x => |P x|) ha ht]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [Function.uncurry_apply_pair, layer, Real.norm_eq_abs]
    split <;> simp [abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Density obtained by multiplying the uniform point by a gamma variable
of shape n+1 and rate one, then dividing by c. -/
def density (K : Set (Vec n)) (c : ℝ) (x : Vec n) : ℝ :=
  Real.exp (-(c * gauge K x)) * (c ^ n / (n.factorial * volume.real K))

private theorem integrate_layers (hc : 0 < c) (P : Vec n → ℝ)
    (hprod : Integrable (Function.uncurry (layer K c P))
      ((volume.restrict (Ioi 0)).prod volume)) :
    Integrable (fun x => P x * density K c x) ∧
      (∫ x, P x * density K c x) = (∫ t in Ioi (0 : ℝ), ∫ x, layer K c P t x) *
        (c ^ n / (n.factorial * volume.real K)) := by
  have hsec (x : Vec n) : P x * density K c x =
      (∫ t in Ioi (0 : ℝ), layer K c P t x) * (c ^ n / (n.factorial * volume.real K)) := by
    rw [layer_time K hc, density, mul_assoc]
  simp_rw [hsec]
  constructor
  · exact hprod.integral_prod_right.mul_const _
  · rw [integral_mul_const, ← integral_integral_swap hprod]

/-- Event probabilities for the product of a uniform point in K and an
independent gamma multiplier divided by c. The inner average conditions on t. -/
theorem law (hK : Body K) (hc : 0 < c) {A : Set (Vec n)} (hA : MeasurableSet A) :
    (∫ x in A, density K c x) =
      ∫ t : ℝ, ProbabilityTheory.gammaPDFReal (n + 1) 1 t *
        avg K (fun y => A.indicator (fun _ => (1 : ℝ)) ((t / c) • y)) := by
  let P := A.indicator (fun _ => (1 : ℝ))
  have hprod : Integrable (Function.uncurry (layer K c P))
      ((volume.restrict (Ioi 0)).prod volume) := by
    have h := layer_integrable (d := 0) hK hc (fun _ => 1) continuous_const (by simp)
    apply (h.indicator (measurable_snd hA)).congr
    refine ae_of_all _ fun ⟨t, x⟩ => ?_
    by_cases hx : x ∈ A <;> simp [P, layer, hx, Set.indicator]
  have he : A.indicator (density K c) = fun x => P x * density K c x := by
    ext x
    by_cases hx : x ∈ A <;> simp [P, hx]
  rw [← integral_indicator hA, he, (integrate_layers hc P hprod).2, ← integral_mul_const]
  calc
    _ = ∫ t in Ioi (0 : ℝ), ProbabilityTheory.gammaPDFReal (n + 1) 1 t *
          avg K (fun y => P ((t / c) • y)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      dsimp only
      rw [layer_dilate hK hc P ht', avg, ProbabilityTheory.gammaPDFReal, ite_eq_left ht'.le,
        Real.one_rpow, Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
        Real.rpow_natCast, one_mul, div_pow]
      have hv := hK.vol_pos
      have hf : (0 : ℝ) < n.factorial := by positivity
      field_simp
    _ = _ := by
      rw [← integral_Ici_eq_integral_Ioi]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [ProbabilityTheory.gammaPDFReal, ite_eq_right (show ¬ 0 ≤ t from ht), zero_mul]

/-- Integrating a homogeneous observable gives its uniform average times
the corresponding gamma moment divided by the scaling factor to degree d. -/
theorem moment (hK : Body K) (hc : 0 < c)
    (P : Vec n → ℝ) (hP : Continuous P)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, P (r • x) = r ^ d * P x) :
    Integrable (fun x => P x * density K c x) ∧
      (∫ x, P x * density K c x) =
        ((n + d).factorial : ℝ) / (n.factorial * c ^ d) * avg K P := by
  obtain ⟨hi, h⟩ := integrate_layers hc P (layer_integrable hK hc P hP hom)
  refine ⟨hi, ?_⟩
  have hs : (∫ t in Ioi (0 : ℝ), ∫ x, layer K c P t x) =
      ((n + d).factorial : ℝ) * ((∫ x in K, P x) / c ^ (n + d)) := by
    rw [← euler, ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun _ ht => layer_space hK hc P hom ht
  rw [h, hs, avg, pow_add]
  have hv := hK.vol_pos
  have hf : (0 : ℝ) < n.factorial := by positivity
  field_simp

end GammaDilation
end Segments
