-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.TailSupport
public import Segments.Berwald

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
open Set MeasureTheory
namespace Cap

/-! Passage from the uniform measure on a body to a scalar survival law.
The layer identities here use non-strict superlevels, including atoms. -/

variable {h : ℕ} {Q : Set (Vec h)} {f : Vec h → ℝ} {U : ℝ}

private theorem bounded_integrable (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hu : ∀ x ∈ Q, f x ≤ U) :
    Integrable f (volume.restrict Q) := by
  apply IntegrableOn.of_bound hQ.compact.measure_lt_top hf.aestronglyMeasurable U
  filter_upwards [ae_restrict_mem hQ.compact.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hn x hx)]
  exact hu x hx

theorem tail_layer_mean (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hu : ∀ x ∈ Q, f x ≤ U) (hU : 0 ≤ U) :
    (∫ y in (0 : ℝ)..U, S Q f y) = avg Q f := by
  have hi := bounded_integrable hQ hf hn hu
  have e := hi.integral_eq_integral_Ioc_meas_le (M := U)
    ((ae_restrict_mem hQ.compact.measurableSet).mono hn)
    ((ae_restrict_mem hQ.compact.measurableSet).mono hu)
  unfold avg S
  rw [intervalIntegral.integral_div, intervalIntegral.integral_of_le hU, e]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro y _
  dsimp only
  rw [measureReal_def, measureReal_def, Measure.restrict_apply
    (measurableSet_le measurable_const hf), inter_comm]
  rfl

theorem tail_layer_sq (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hu : ∀ x ∈ Q, f x ≤ U) (hU : 0 ≤ U) :
    2 * (∫ y in (0 : ℝ)..U, y * S Q f y) = avg Q (fun x => f x ^ 2) := by
  have e := tail_layer_mean hQ (hf.pow_const 2) (fun _ _ => sq_nonneg _)
    (fun x hx => pow_le_pow_left₀ (hn x hx) (hu x hx) 2) (sq_nonneg U)
  have d : ∀ x ∈ Ioo (min 0 U) (max 0 U), HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    intro x _
    simpa using! (hasDerivAt_id' x).pow 2
  have hp : ∀ x ∈ Ioo (min 0 U) (max 0 U), 0 ≤ 2 * x := by
    rw [min_eq_left hU]
    exact fun x hx => mul_nonneg (by norm_num) hx.1.le
  have swap := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := S Q (fun x => f x ^ 2)) (by fun_prop) d hp
  simp only [zero_pow (by decide : 2 ≠ 0), smul_eq_mul, Function.comp_apply] at swap
  rw [← e, ← swap, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hU] at hy
  have sets : {x ∈ Q | y ^ 2 ≤ f x ^ 2} = {x ∈ Q | y ≤ f x} := by
    ext x
    exact and_congr_right fun hx => sq_le_sq₀ hy.1 (hn x hx)
  dsimp only [S]
  rw [sets, mul_assoc]

theorem tail_centered_variance (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hp : ∀ x ∈ Q, f x ≤ f 0) (ha : avg Q f = 1) :
    avg Q (fun x => (f x - 1) ^ 2) = variance Q f := by
  have hi := bounded_integrable hQ hf hn hp
  have hs := bounded_integrable hQ (hf.pow_const 2) (fun _ _ => sq_nonneg _)
    (fun x hx => pow_le_pow_left₀ (hn x hx) (hp x hx) 2)
  have h1 : Integrable (fun _ => (1 : ℝ)) (volume.restrict Q) :=
    integrableOn_const hQ.compact.measure_lt_top.ne
  have e : avg Q (fun x => (f x - 1) ^ 2) = avg Q (fun x => f x ^ 2) - 2 * avg Q f + 1 := by
    have he (x : Vec h) : (f x - 1) ^ 2 = f x ^ 2 - 2 * f x + 1 := by ring
    simp only [avg, he]
    have hsub : Integrable (fun x => f x ^ 2 - 2 * f x) (volume.restrict Q) :=
      hs.sub (hi.const_mul 2)
    rw [integral_add hsub h1, integral_sub hs (hi.const_mul 2),
        integral_const_mul, setIntegral_const, smul_eq_mul]
    field_simp [hQ.vol_pos.ne']
  rw [e, variance, ha]
  ring

/-- A normalized chord with a concave survival root satisfies all scalar
hypotheses. Only concavity up to the peak is used. -/
theorem tail_law (hQ : Body Q) (hf : Measurable f)
    (hn : ∀ x ∈ Q, 0 ≤ f x) (hp : ∀ x ∈ Q, f x ≤ f 0) (ha : avg Q f = 1)
    (hg : ConcaveOn ℝ (Icc 0 (f 0)) (fun x => S Q f x ^ ((h : ℝ)⁻¹))) :
    TailLaw h (S Q f) (f 0) (variance Q f) := by
  obtain ⟨x, hx⟩ := hQ.full
  have h0 := (hn x (interior_subset hx)).trans (hp x (interior_subset hx))
  refine ⟨h0, ?_, fun _ => div_nonneg measureReal_nonneg measureReal_nonneg,
    ?_, ?_, hg, ?_, ?_⟩
  · have he : {x ∈ Q | 0 ≤ f x} = Q := by
      ext y
      exact ⟨fun hy => hy.1, fun hy => ⟨hy, hn y hy⟩⟩
    rw [S, he, div_self hQ.vol_pos.ne']
  · intro s t hst
    apply div_le_div_of_nonneg_right _ measureReal_nonneg
    exact measureReal_mono (fun y hy => ⟨hy.1, hst.trans hy.2⟩)
      (measure_ne_top_of_subset (fun y hy => hy.1) hQ.compact.measure_lt_top.ne)
  · intro t ht
    have he : {x ∈ Q | t ≤ f x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy => ht.not_ge (hy.2.trans (hp y hy.1))
    simp [S, he]
  · intro T ht
    exact (tail_layer_mean hQ hf hn (fun y hy => (hp y hy).trans ht) (h0.trans ht)).trans ha
  · intro T ht
    rw [tail_layer_sq hQ hf hn (fun y hy => (hp y hy).trans ht) (h0.trans ht),
      variance, ha, one_pow]

/-- The closed sublevel event is disjoint from all higher superlevels.
The right-limit comparison gives the desired endpoint convention. -/
theorem tail_sublevel (hQ : Body Q) (hf : Measurable f) (hh : 2 ≤ h)
    {M w r : ℝ} (H : TailLaw h (S Q f) M w) (hr : r ∈ Ico 0 M) :
    volume.real {x ∈ Q | f x ≤ r} / volume.real Q ≤ 1 - S Q f r := by
  rw [le_sub_comm]
  apply H.le_of_right hh hr
  intro t ht
  let A := {x ∈ Q | f x ≤ r}
  let B := {x ∈ Q | t ≤ f x}
  have ha : A ⊆ Q := fun _ hx => hx.1
  have hb : B ⊆ Q := fun _ hx => hx.1
  have hd : Disjoint B A := Set.disjoint_left.mpr fun _ hx hy => ht.not_ge (hx.2.trans hy.2)
  have mev : MeasurableSet A := hQ.compact.measurableSet.inter
    (measurableSet_le hf measurable_const)
  have hv : volume Q ≠ ⊤ := hQ.compact.measure_lt_top.ne
  change volume.real B / volume.real Q ≤ 1 - volume.real A / volume.real Q
  rw [le_sub_iff_add_le, ← add_div, ← measureReal_union hd mev
      (measure_ne_top_of_subset hb hv) (measure_ne_top_of_subset ha hv),
      div_le_iff₀ hQ.vol_pos, one_mul]
  exact measureReal_mono (union_subset hb ha) hv

/-- There is no atom at a level strictly below the peak, including zero. -/
theorem tail_sublevel_eq (hQ : Body Q) (hf : Measurable f) (hh : 2 ≤ h)
    {M w r : ℝ} (H : TailLaw h (S Q f) M w) (hr : r ∈ Ico 0 M) :
    volume.real {x ∈ Q | f x ≤ r} / volume.real Q = 1 - S Q f r := by
  apply le_antisymm (tail_sublevel hQ hf hh H hr)
  let A := {x ∈ Q | f x ≤ r}
  let B := {x ∈ Q | r ≤ f x}
  have e : A ∪ B = Q := by
    ext x
    exact ⟨fun hx => hx.elim (·.1) (·.1),
      fun hx => (le_total (f x) r).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
  have le := measureReal_union_le (μ := volume) A B
  rw [e] at le
  change 1 - volume.real B / volume.real Q ≤ volume.real A / volume.real Q
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hQ.vol_pos, one_mul]
  exact le

end Cap
end Segments
