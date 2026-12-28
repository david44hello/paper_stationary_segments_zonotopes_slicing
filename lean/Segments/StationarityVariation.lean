-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.StationarityIntegral

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments
namespace Chord

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b : ℝ}

/-- Bounds for the parameter, the base and the two chord functions put
both the slice integral and its derivative on a compact set. -/
private theorem differentiate_slices (hD : Data Q m r b)
    (F G : ℝ × Vec h × ℝ × ℝ → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hderiv : ∀ (t : ℝ) (x : Vec h) (a u : ℝ),
      HasDerivAt (fun s => F (s,x,a,u)) (G (t,x,a,u)) t) :
    IntegrableOn (fun x => G (b,x,m x,r x)) Q ∧
    HasDerivAt (fun t => ∫ x in Q, F (t,x,m x,r x)) (∫ x in Q, G (b,x,m x,r x)) b := by
  obtain ⟨C, hC⟩ := hD.bounded
  let I := Icc (b-1) (b+1)
  let S := I ×ˢ (Q ×ˢ (Icc (-C) C ×ˢ Icc (-C) C))
  have hS : IsCompact S :=
    isCompact_Icc.prod (hD.body.compact.prod (isCompact_Icc.prod isCompact_Icc))
  have hmem (x : Vec h) (hx : x ∈ Q) (t : ℝ) (ht : t ∈ I) : (t,x,m x,r x) ∈ S :=
    ⟨ht, hx, abs_le.mp (hC x hx).1, abs_le.mp (hC x hx).2⟩
  have hmeas (t : ℝ) : Measurable (fun x => (t,x,m x,r x)) :=
    measurable_const.prodMk (measurable_id.prodMk (hD.measurable_m.prodMk hD.measurable_r))
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hG.continuousOn
  have hQ := hD.body.compact.measurableSet
  have hI : I ∈ 𝓝 b := Icc_mem_nhds (by linarith) (by linarith)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict Q) (F := fun t x => F (t,x,m x,r x))
    (F' := fun t x => G (t,x,m x,r x)) (bound := fun _ => B) hI
    (Eventually.of_forall fun t => (hF.measurable.comp (hmeas t)).aestronglyMeasurable)
    ?_ (hG.measurable.comp (hmeas b)).aestronglyMeasurable ?_
    (integrableOn_const hD.body.compact.measure_lt_top.ne)
    (Eventually.of_forall fun x t _ => hderiv t x (m x) (r x))
  · apply IntegrableOn.of_bound hD.body.compact.measure_lt_top
      (hF.measurable.comp (hmeas b)).aestronglyMeasurable A
    filter_upwards [ae_restrict_mem hQ] with x hx
    exact hA _ (hmem x hx b (mem_of_mem_nhds hI))
  · filter_upwards [ae_restrict_mem hQ] with x hx t ht
    exact hB _ (hmem x hx t ht)

theorem hasDerivAt_volume_band (hD : Data Q m r b) (hb : 0 < b) :
    HasDerivAt (fun t => volume.real (band Q m (fun x => r x + (t-b))))
      (2 * volume.real Q) b := by
  have H := (differentiate_slices hD
    (fun p => 2 * (p.2.2.2 + (p.1-b))) (fun _ => 2)
    (by fun_prop) continuous_const (by
      intro t x a u
      simpa using (((hasDerivAt_id' t).sub_const b).const_add u).const_mul 2)).2
  simp only [setIntegral_const, smul_eq_mul, mul_comm (volume.real Q)] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hb] with t ht
  apply volume_band (r := fun x => r x + (t-b)) hD.body.compact.measurableSet
    (measurableSet_band hD.body.compact.measurableSet hD.measurable_m
      (hD.measurable_r.add measurable_const))
  · have hf := hD.integrableOn_band_add (t-b) (continuous_const (y := (1 : ℝ)))
    simpa [integrableOn_const_iff] using hf
  · intro x hx
    linarith [hD.width x hx]

/-- The sum of the two boundary contributions to a second moment. -/
def sliceSlope (m r : Vec h → ℝ) (i j : Fin (h+1)) (x : Vec h) : ℝ :=
  2 * ((Fin.cons (m x) x : Vec (h+1)) i * (Fin.cons (m x) x : Vec (h+1)) j +
    (if i = 0 ∧ j = 0 then 1 else 0) * r x ^ 2)

private theorem deriv_fiber_second (t b u c d : ℝ) :
    HasDerivAt (fun s => 2*(u+(s-b))*(c + d * (u+(s-b))^2/3))
      (2*(c + d * (u+(t-b))^2)) t := by
  have hu := ((hasDerivAt_id' t).sub_const b).const_add u
  apply ((hu.const_mul 2).mul ((((hu.fun_pow 2).const_mul d).div_const 3).const_add c)).congr_deriv
  ring

private theorem continuous_center (i : Fin (h+1)) :
    Continuous (fun p : ℝ × Vec h × ℝ × ℝ => (Fin.cons p.2.2.1 p.2.1 : Vec (h+1)) i) := by
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop

/-- Differentiate a raw second moment as the same constant is added to
every half-length. The positive lower bound is only needed near b. -/
theorem hasDerivAt_integral_band_mul (hD : Data Q m r b) (hb : 0 < b) (i j : Fin (h+1)) :
    IntegrableOn (sliceSlope m r i j) Q ∧
    HasDerivAt (fun t => ∫ z in band Q m (fun x => r x + (t-b)), z i * z j)
      (∫ x in Q, sliceSlope m r i j x) b := by
  let d : ℝ := if i = 0 ∧ j = 0 then 1 else 0
  let c := fun p : ℝ × Vec h × ℝ × ℝ =>
    (Fin.cons p.2.2.1 p.2.1 : Vec (h+1)) i * (Fin.cons p.2.2.1 p.2.1 : Vec (h+1)) j
  have hc : Continuous c := (continuous_center i).mul (continuous_center j)
  have H := differentiate_slices hD
    (fun p => 2*(p.2.2.2+(p.1-b))*(c p + d * (p.2.2.2+(p.1-b))^2/3))
    (fun p => 2*(c p + d * (p.2.2.2+(p.1-b))^2))
    (by fun_prop) (by fun_prop)
    (fun t x a u => deriv_fiber_second t b u (c (t,x,a,u)) d)
  simp only [sub_self, add_zero] at H
  refine ⟨H.1, H.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [lt_mem_nhds hb] with t ht
  exact integral_band_mul (r := fun x => r x + (t-b)) hD.body.compact.measurableSet
    (measurableSet_band hD.body.compact.measurableSet hD.measurable_m
      (hD.measurable_r.add measurable_const))
    (fun x hx => by linarith [hD.width x hx]) i j
    (hD.integrableOn_band_add (t-b) (by fun_prop))

end Chord
end Segments
