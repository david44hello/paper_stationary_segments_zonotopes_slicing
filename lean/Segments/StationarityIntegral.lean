-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ChordDefs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Chord

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b : ℝ}

/-- Slice a measurable band by vertical lines. Empty fibers contribute zero. -/
theorem integral_band {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hQ : MeasurableSet Q) (hS : MeasurableSet (band Q m r))
    {f : Vec (h+1) → F} (hf : IntegrableOn f (band Q m r)) :
    (∫ z in band Q m r, f z) =
      ∫ x in Q, ∫ t in Icc (m x - r x) (m x + r x), f (Fin.cons t x) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (h+1) => ℝ) 0).symm
  have he : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (Vec h)))
      volume := (volume_preserving_piFinSuccAbove (fun _ : Fin (h+1) => ℝ) 0).symm
  have heq (t : ℝ) (x : Vec h) : e (t,x) = Fin.cons t x := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  let g := (band Q m r).indicator f
  have hg : Integrable g := (integrable_indicator_iff hS).mpr hf
  have hge := (he.integrable_comp_emb e.measurableEmbedding).mpr hg
  rw [← integral_indicator hS, ← he.integral_comp' g, integral_prod_symm (fun p => g (e p)) hge,
    ← integral_indicator hQ]
  apply integral_congr_ae
  filter_upwards with x
  simp only [heq, g]
  have tail (t : ℝ) : (Fin.cons t x : Vec (h+1)) ∘ Fin.succ = x := by
    ext
    simp
  by_cases hx : x ∈ Q
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Icc]
    simp [Set.indicator, band, tail, hx]
  · simp [Set.indicator, band, tail, hx]

theorem measurableSet_band (hQ : MeasurableSet Q) (hm : Measurable m) (hr : Measurable r) :
    MeasurableSet (band Q m r) := by
  have ht : Measurable (fun z : Vec (h+1) => z ∘ Fin.succ) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.succ)
  exact (hQ.preimage ht).inter
    ((measurableSet_le ((hm.sub hr).comp ht) (measurable_pi_apply 0)).inter
      (measurableSet_le (measurable_pi_apply 0) ((hm.add hr).comp ht)))

/-- A constant change of all half-lengths leaves the band inside a compact cylinder. -/
theorem Data.integrableOn_band_add (hD : Data Q m r b) (s : ℝ)
    {f : Vec (h+1) → ℝ} (hf : Continuous f) :
    IntegrableOn f (band Q m (fun x => r x + s)) := by
  obtain ⟨C, hC⟩ := hD.bounded
  let W := 2*C + |s|
  let g : ℝ × Vec h → Vec (h+1) := fun z => Fin.cons z.1 z.2
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => simpa [g] using (continuous_fst : Continuous (Prod.fst : ℝ × Vec h → ℝ))
    | succ j =>
      simp only [g, Fin.cons_succ]
      fun_prop
  have hc : IsCompact (g '' (Icc (-W) W ×ˢ Q)) :=
    (isCompact_Icc.prod hD.body.compact).image hg
  apply (hf.continuousOn.integrableOn_compact hc).mono_set
  intro z hz
  obtain ⟨hx, hl, hu⟩ := hz
  obtain ⟨hm, hr⟩ := hC _ hx
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  refine ⟨(z 0, z ∘ Fin.succ), ⟨?_, hx⟩, ?_⟩
  · change z 0 ∈ Icc (-W) W
    unfold W
    constructor <;> linarith [(abs_le.mp hr).2, le_abs_self s]
  · ext i
    cases i using Fin.cases <;> simp [g]

theorem volume_band (hQ : MeasurableSet Q) (hS : MeasurableSet (band Q m r))
    (hfin : volume (band Q m r) < ⊤) (hr : ∀ x ∈ Q, 0 ≤ r x) :
    volume.real (band Q m r) = ∫ x in Q, 2 * r x := by
  have H := integral_band hQ hS (integrableOn_const (C := (1 : ℝ)) hfin.ne)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at H
  refine H.trans (setIntegral_congr_fun hQ ?_)
  intro x hx
  dsimp only
  rw [Real.volume_real_Icc_of_le (by linarith [hr x hx])]
  ring

private theorem fiber_second (a u : ℝ) (hu : 0 ≤ u) (x : Vec h) (i j : Fin (h+1)) :
    (∫ t in Icc (a-u) (a+u), (Fin.cons t x : Vec (h+1)) i * (Fin.cons t x : Vec (h+1)) j) =
      2*u*((Fin.cons a x : Vec (h+1)) i * (Fin.cons a x : Vec (h+1)) j +
        (if i = 0 ∧ j = 0 then 1 else 0) * u^2/3) := by
  have hle : a-u ≤ a+u := by linarith
  have h1 : (∫ t in Icc (a-u) (a+u), t) = 2*u*a := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle, integral_id]
    ring
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,
    Fin.cons_succ, Fin.succ_ne_zero, and_self, false_and, and_false, ite_true, ite_false]
  · simp_rw [← sq]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle, integral_pow]
    norm_num
    ring
  · rw [integral_mul_const, h1]
    ring
  · rw [integral_const_mul, h1]
    ring
  · rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
    ring

/-- Unnormalized second moments. The quadratic correction occurs only
in the vertical diagonal entry. -/
theorem integral_band_mul (hQ : MeasurableSet Q) (hS : MeasurableSet (band Q m r))
    (hr : ∀ x ∈ Q, 0 ≤ r x) (i j : Fin (h+1))
    (hf : IntegrableOn (fun z : Vec (h+1) => z i * z j) (band Q m r)) :
    (∫ z in band Q m r, z i * z j) = ∫ x in Q,
      2*r x*((Fin.cons (m x) x : Vec (h+1)) i * (Fin.cons (m x) x : Vec (h+1)) j +
        (if i = 0 ∧ j = 0 then 1 else 0) * r x^2/3) :=
  (integral_band hQ hS hf).trans (setIntegral_congr_fun hQ
    (fun x hx => fiber_second (m x) (r x) (hr x hx) x i j))

end Chord
end Segments
