-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.StationarityIntegral
public import Segments.Uniform

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false

namespace Chord.Forward

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b : ℝ}

/-! A Cauchy–Schwarz estimate for the density R on the uniform base.
We integrate a square with an arbitrary real parameter. This also handles
the case where the two probability measures coincide. -/

theorem avg_const (hQ : Body Q) (c : ℝ) : avg Q (fun _ => c) = c := by
  rw [avg, setIntegral_const, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hQ.vol_pos.ne']

theorem avg_mul (Q : Set (Vec h)) (c : ℝ) (f : Vec h → ℝ) :
    avg Q (fun x => c * f x) = c * avg Q f := by
  rw [avg, avg, integral_const_mul, mul_div_assoc]

theorem avg_add {f g : Vec h → ℝ} (hf : IntegrableOn f Q) (hg : IntegrableOn g Q) :
    avg Q (fun x => f x + g x) = avg Q f + avg Q g := by
  rw [avg, avg, avg, integral_add hf hg, add_div]

theorem avg_sub {f g : Vec h → ℝ} (hf : IntegrableOn f Q) (hg : IntegrableOn g Q) :
    avg Q (fun x => f x - g x) = avg Q f - avg Q g := by
  rw [avg, avg, avg, integral_sub hf hg, sub_div]

theorem avg_mono (hQ : Body Q) {f g : Vec h → ℝ}
    (hf : IntegrableOn f Q) (hg : IntegrableOn g Q) (hle : ∀ x ∈ Q, f x ≤ g x) :
    avg Q f ≤ avg Q g :=
  div_le_div_of_nonneg_right (setIntegral_mono_on hf hg hQ.compact.measurableSet hle)
    hQ.vol_pos.le

private theorem int_of_bound (hQ : Body Q) {f : Vec h → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ x ∈ Q, ‖f x‖ ≤ C) : IntegrableOn f Q := by
  refine IntegrableOn.of_bound hQ.compact.measure_lt_top hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hQ.compact.measurableSet] with x hx
  exact hC x hx

/-- A continuous function of the base point, midpoint and radius is integrable,
even if the endpoint functions are discontinuous at the boundary. -/
theorem int_data (hD : Data Q m r b) (F : Vec h → ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : Vec h × ℝ × ℝ => F p.1 p.2.1 p.2.2)) :
    IntegrableOn (fun x => F x (m x) (r x)) Q := by
  obtain ⟨C, hC⟩ := hD.bounded
  have hc := hD.body.compact.prod
    ((isCompact_Icc (a := -C) (b := C)).prod (isCompact_Icc (a := -C) (b := C)))
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hF.continuousOn
  refine int_of_bound hD.body (hF.measurable.comp (measurable_id.prodMk
    (hD.measurable_m.prodMk hD.measurable_r))) B ?_
  intro x hx
  exact hB (x, m x, r x) ⟨hx, abs_le.mp (hC x hx).1, abs_le.mp (hC x hx).2⟩

theorem avg_r_pos (hb : 0 < b) (hD : Data Q m r b) : 0 < avg Q r := by
  have hi : IntegrableOn r Q := int_data hD (fun _ _ u => u) (by fun_prop)
  have he := avg_mono hD.body (integrableOn_const hD.body.compact.measure_lt_top.ne)
    hi hD.width
  rw [avg_const hD.body] at he
  exact hb.trans_le he

theorem int_reciprocal (hb : 0 < b) (hD : Data Q m r b) :
    IntegrableOn (fun x => 1 / (r x / avg Q r)) Q := by
  have hp := avg_r_pos hb hD
  refine int_of_bound hD.body (measurable_const.div (hD.measurable_r.div_const _))
    (1 / (b / avg Q r)) ?_
  intro x hx
  have hr := hb.trans_le (hD.width x hx)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity)
    (div_le_div_of_nonneg_right (hD.width x hx) hp.le)

theorem avg_R (hb : 0 < b) (hD : Data Q m r b) :
    avg Q (fun x => r x / avg Q r) = 1 := by
  simp_rw [div_eq_mul_inv (r _) (avg Q r), mul_comm _ (avg Q r)⁻¹]
  rw [avg_mul, inv_mul_cancel₀ (avg_r_pos hb hD).ne']

/-- The reciprocal moment gap is nonnegative, including constant radii. -/
theorem W_nonneg (hb : 0 < b) (hD : Data Q m r b) :
    0 ≤ avg Q (fun x => 1 / (r x / avg Q r)) - 1 := by
  let R := fun x => r x / avg Q r
  have hi : IntegrableOn R Q := int_data hD (fun _ _ u => u / avg Q r) (by fun_prop)
  have he : avg Q (fun _ => 2) ≤ avg Q (fun x => 1 / R x + R x) := by
    refine avg_mono hD.body (integrableOn_const hD.body.compact.measure_lt_top.ne)
      ((int_reciprocal hb hD).add hi) ?_
    intro x hx
    have hr : 0 < R x := div_pos (hb.trans_le (hD.width x hx)) (avg_r_pos hb hD)

    field_simp
    nlinarith [sq_nonneg (R x - 1)]
  rw [avg_const hD.body, avg_add (int_reciprocal hb hD) hi, avg_R hb hD] at he
  linarith

/-- Cauchy–Schwarz for the centered function f in the law with density R.
The other factor is 1/R - 1, whose second moment is the reciprocal gap. -/
theorem weighted_cauchy (hQ : Body Q) {R f : Vec h → ℝ}
    (hR : ∀ x ∈ Q, 0 < R x) (hR1 : avg Q R = 1)
    (hRf : avg Q (fun x => R x * f x) = 0)
    (iR : IntegrableOn R Q) (iI : IntegrableOn (fun x => 1 / R x) Q)
    (iF : IntegrableOn f Q) (iM : IntegrableOn (fun x => R x * f x) Q)
    (iV : IntegrableOn (fun x => R x * f x ^ 2) Q) :
    avg Q f ^ 2 ≤ (avg Q (fun x => 1 / R x) - 1) * avg Q (fun x => R x * f x ^ 2) := by
  have i2 : IntegrableOn (fun _ => (2 : ℝ)) Q :=
    integrableOn_const hQ.compact.measure_lt_top.ne
  have iSum : IntegrableOn (fun x => 1 / R x + R x) Q := iI.add iR
  have iW : IntegrableOn (fun x => 1 / R x + R x - 2) Q := iSum.sub i2
  have he (y : ℝ) :
      0 ≤ (avg Q (fun x => 1 / R x) - 1) * (y * y) +
        (-2 * avg Q f) * y + avg Q (fun x => R x * f x ^ 2) := by
    have iL : IntegrableOn (fun x => 2 * y * f x) Q := iF.integrable.const_mul _
    have iA : IntegrableOn (fun x => y ^ 2 * (1 / R x + R x - 2)) Q :=
      iW.integrable.const_mul _
    have iB : IntegrableOn (fun x => 2 * y * (R x * f x)) Q := iM.integrable.const_mul _
    have iAB : IntegrableOn (fun x => y ^ 2 * (1 / R x + R x - 2) +
        2 * y * (R x * f x)) Q := iA.add iB
    have hle : avg Q (fun x => 2 * y * f x) ≤
        avg Q (fun x => y ^ 2 * (1 / R x + R x - 2) +
          2 * y * (R x * f x) + R x * f x ^ 2) := by
      refine avg_mono hQ iL (iAB.add iV) ?_
      intro x hx
      have hr := hR x hx

      field_simp
      linarith only [sq_nonneg (R x * f x + y * (R x - 1))]
    rw [avg_add iAB iV, avg_add iA iB, avg_mul, avg_mul, avg_mul,
      avg_sub iSum i2, avg_add iI iR, hR1, hRf, avg_const hQ] at hle
    linarith only [hle]
  have hd := discrim_le_zero he
  unfold discrim at hd
  linarith only [hd]

end Chord.Forward
end Segments
