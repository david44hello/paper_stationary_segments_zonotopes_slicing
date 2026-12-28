-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.TailRatio
public import Segments.Match

@[expose] public section
noncomputable section
namespace Segments
set_option autoImplicit false
open Set MeasureTheory
namespace Cap

/-! The near estimates of §3. -/

open Chord.Forward
variable {h : ℕ} {Q : Set (Vec h)} {f : Vec h → ℝ} {c d D : ℝ}

private theorem deficit_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => max (1 - t) 0 ^ 3) (-(3 * max (1 - x) 0 ^ 2)) x := by
  have hl (hx : x ≤ 1) : HasDerivWithinAt (fun t : ℝ => max (1 - t) 0 ^ 3)
      (-(3 * max (1 - x) 0 ^ 2)) (Iic 1) x := by
    rw [max_eq_left (sub_nonneg.mpr hx)]
    have hd : HasDerivAt (fun t : ℝ => (1 - t) ^ 3) (-(3 * (1 - x) ^ 2)) x := by
      convert ((hasDerivAt_id' x).const_sub 1).pow 3 using 1
      norm_num
    apply hd.hasDerivWithinAt.congr_of_mem _ hx
    intro t ht
    rw [max_eq_left (sub_nonneg.mpr ht)]
  have hr (hx : 1 ≤ x) : HasDerivWithinAt (fun t : ℝ => max (1 - t) 0 ^ 3)
      (-(3 * max (1 - x) 0 ^ 2)) (Ici 1) x := by
    rw [max_eq_right (sub_nonpos.mpr hx), zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero]
    apply (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ hx
    intro t ht
    simp [max_eq_right (sub_nonpos.mpr (show 1 ≤ t from ht))]
  rcases lt_trichotomy x 1 with h | h | h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · have he := (hl h.le).union (hr h.ge)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at he
  · exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

private theorem deficit_concave (d : ℝ) :
    ConcaveOn ℝ (Ici d) (fun x : ℝ => -(3 * max (1 - x) 0 ^ 2)) := by
  have hc : ConvexOn ℝ (Ici d) (fun x : ℝ => max (1 - x) 0) :=
    ((convexOn_const (1 : ℝ) (convex_Ici d)).sub (concaveOn_id (convex_Ici d))).sup
      (convexOn_const (0 : ℝ) (convex_Ici d))
  exact ((hc.pow (fun _ _ => le_max_right _ _) 2).smul (by norm_num : (0 : ℝ) ≤ 3)).neg

private theorem integral_deficit :
    (∫ t in Icc (0 : ℝ) 1, (1 - t) ^ 3) = 1 / 4 := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => -((1 - x) ^ 4) / 4) ((1 - t) ^ 3) t := by
    convert (((hasDerivAt_id' t).const_sub 1).pow 4).neg.div_const 4 using 1
    norm_num
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- The cap atom contributes zero and the density is at most h m on [0,1]. -/
private theorem expect_deficit_le (h : ℕ) (hc : c ∈ Icc 0 1) :
    expect h c (fun t => max (1 - t) 0 ^ 3) ≤ (h : ℝ) * m h c / 4 := by
  have hcut : 1 ≤ 1 / P h c := (le_div_iff₀ (P_pos h hc)).mpr (by
    rw [one_mul]
    exact P_le_one h hc)
  have hzero (x : ℝ) (hx : 1 ≤ x) : max (1 - x) 0 ^ 3 = 0 := by
    rw [max_eq_right (sub_nonpos.mpr hx), zero_pow (by decide : 3 ≠ 0)]
  rw [expect, hzero _ hcut, mul_zero, add_zero,
    intervalIntegral.integral_of_le (cut_pos h hc).le, ← integral_Icc_eq_integral_Ioc]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (show Icc 0 1 ⊆ Icc 0 (1 / P h c) from Icc_subset_Icc_right hcut) (by
      intro x hx
      rw [hzero x (le_of_not_ge fun he => hx.2 ⟨hx.1.1, he⟩), zero_mul])]
  calc
    _ ≤ ∫ t in Icc (0 : ℝ) 1, (h : ℝ) * m h c * (1 - t) ^ 3 := by
      apply setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
        (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc
      intro x hx
      rw [max_eq_left (sub_nonneg.mpr hx.2), mul_comm ((h : ℝ) * m h c) ((1 - x) ^ 3)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hx.2) 3)
      exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (m_nonneg h hc))
        (pow_le_one₀ (base_nonneg h hc (hx.2.trans hcut))
          (sub_le_self _ (mul_nonneg (m_nonneg h hc) hx.1)))
    _ = _ := by rw [integral_const_mul, integral_deficit]; ring

theorem Matched.deficit_cube (H : Matched Q f c) :
    avg Q (fun x => max (1 - f x) 0 ^ 3) ≤ 3 * v h c / 4 := by
  have he := H.concave_deriv (d := 0) (D := 1) zero_le_one
    (φ := fun x => max (1 - x) 0 ^ 3) (fun x _ => deficit_deriv x) (deficit_concave 0)
  simp only [one_mul, zero_add] at he
  exact he.trans ((expect_deficit_le h H.param').trans
    (div_le_div_of_nonneg_right (h_mul_m_le_three_mul_v h H.param) (by norm_num)))

private theorem Matched.int_profile (H : Matched Q f c) (g : ℝ → ℝ) (hg : Continuous g) :
    IntegrableOn (fun x => g (f x)) Q := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := f 0)).exists_bound_of_continuousOn
    hg.continuousOn
  refine IntegrableOn.of_bound H.data.body.compact.measure_lt_top
    (hg.measurable.comp H.data.meas).aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem H.data.body.compact.measurableSet] with x hx
  exact hB _ ⟨H.data.nonneg x hx, H.data.peak x hx⟩

private theorem cube_le_deficit (r : ℝ) :
    (1 - r) ^ 3 ≤ max (1 - r) 0 ^ 3 := by
  rcases le_total r 1 with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 3 ≠ 0), pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h)

private theorem reciprocal_le_deficit {r : ℝ} (hd : 0 < d) (hr : d ≤ r) :
    1 / r ≤ 2 - r + (r - 1) ^ 2 + (1 / d) * max (1 - r) 0 ^ 3 := by
  have hp := hd.trans_le hr
  calc
    _ = 2 - r + (r - 1) ^ 2 + (1 / r) * (1 - r) ^ 3 := by field_simp; ring
    _ ≤ _ := by
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_left (cube_le_deficit r) (by positivity : 0 ≤ 1 / r)).trans
        (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hd hr)
          (pow_nonneg (le_max_right _ _) _))

/-- Equation (near) for the affine profile R = d + D f, with z its centered
second moment. The split d + D = 1 ensures that R has mean one. -/
theorem Matched.near (H : Matched Q f c) (hd : 0 < d) (hD : 0 < D) (he : d + D = 1) :
    let R := fun x => d + D * f x
    let z := avg Q (fun x => (R x - 1) ^ 2)
    avg Q (fun x => max (1 - R x) 0 ^ 3) ≤ 3 * D * z / 4 ∧
    -(3 * D * z) / 4 ≤ avg Q (fun x => (R x - 1) ^ 3) ∧
    (avg Q (fun x => 1 / R x) - 1) / z ≤ 1 + 3 * D / (4 * d) := by
  intro R z
  have hQ := H.data.body
  have hr (x : Vec h) (hx : x ∈ Q) : d ≤ R x :=
    le_add_of_nonneg_right (mul_nonneg hD.le (H.data.nonneg x hx))
  have hz : z = D ^ 2 * v h c := by
    have e : (fun x => (R x - 1) ^ 2) = fun x => D ^ 2 * (f x - 1) ^ 2 := by
      ext x
      rw [← mul_pow]
      congr 1
      dsimp [R]
      linarith
    unfold z
    rw [e, avg_mul, H.variance]
  have hzpos : 0 < z := by
    rw [hz, H.variance]
    exact mul_pos (pow_pos hD _) H.data.pos
  have hc : avg Q (fun x => max (1 - R x) 0 ^ 3) ≤ 3 * D * z / 4 := by
    have e : (fun x => max (1 - R x) 0 ^ 3) =
        fun x => D ^ 3 * max (1 - f x) 0 ^ 3 := by
      ext x
      rw [← mul_pow, mul_max_of_nonneg _ _ hD.le, mul_zero,
        show 1 - R x = D * (1 - f x) by dsimp [R]; linarith]
    rw [e, avg_mul, hz]
    exact (mul_le_mul_of_nonneg_left H.deficit_cube (pow_nonneg hD.le 3)).trans_eq (by ring)
  have hi : IntegrableOn (fun x => max (1 - R x) 0 ^ 3) Q :=
    H.int_profile (fun a => max (1 - (d + D * a)) 0 ^ 3) (by fun_prop)
  refine ⟨hc, ?_, ?_⟩
  · have hj : IntegrableOn (fun x => (R x - 1) ^ 3) Q :=
      H.int_profile (fun a => (d + D * a - 1) ^ 3) (by fun_prop)
    have hm := avg_mono hQ hj.neg hi (fun x _ => by
      change -((R x - 1) ^ 3) ≤ _
      rw [show -((R x - 1) ^ 3) = (1 - R x) ^ 3 by ring]
      exact cube_le_deficit (R x))
    change avg Q (fun x => -((R x - 1) ^ 3)) ≤ _ at hm
    rw [avg, integral_neg, neg_div] at hm
    unfold avg at hc hm ⊢
    linarith only [hm, hc]
  · have hir : IntegrableOn (fun x => 1 / R x) Q := by
      have hmeas : Measurable R := measurable_const.add (measurable_const.mul H.data.meas)
      refine IntegrableOn.of_bound hQ.compact.measure_lt_top
        (measurable_const.div hmeas).aestronglyMeasurable (1/d) ?_
      filter_upwards [ae_restrict_mem hQ.compact.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (hd.trans_le (hr x hx)))]
      exact one_div_le_one_div_of_le hd (hr x hx)
    have hR : IntegrableOn R Q := H.int_profile (fun a => d + D * a) (by fun_prop)
    have h2 : IntegrableOn (fun _ : Vec h => (2 : ℝ)) Q :=
      integrableOn_const hQ.compact.measure_lt_top.ne
    have hsq : IntegrableOn (fun x => (R x - 1) ^ 2) Q :=
      H.int_profile (fun a => (d + D * a - 1) ^ 2) (by fun_prop)
    have hlin : IntegrableOn (fun x => 2 - R x) Q := h2.sub hR
    have hsum : IntegrableOn (fun x => 2 - R x + (R x - 1) ^ 2) Q := hlin.add hsq
    have hm : avg Q (fun x => 1 / R x) ≤
        avg Q (fun x => 2 - R x + (R x - 1) ^ 2 + (1/d) * max (1 - R x) 0 ^ 3) :=
      avg_mono hQ hir (hsum.add (hi.const_mul _))
        (fun x hx => reciprocal_le_deficit hd (hr x hx))
    have hmean : avg Q R = 1 := by
      have hf : IntegrableOn f Q := H.int_profile id continuous_id
      unfold R
      rw [avg_add (integrableOn_const hQ.compact.measure_lt_top.ne) (hf.const_mul D),
        avg_const hQ, avg_mul, H.data.mean, mul_one, he]
    rw [avg_add hsum (hi.const_mul (1/d)), avg_add hlin hsq,
      avg_sub h2 hR, avg_const hQ, hmean, avg_mul] at hm
    apply (div_le_iff₀ hzpos).mpr
    refine (sub_le_sub (hm.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1/d)))) le_rfl).trans_eq ?_
    change 2 - 1 + z + 1 / d * (3 * D * z / 4) - 1 = _
    ring

open Chord.Stats

/-- Equation (near) in the variables of `Chord.Stats`. The last two conclusions
have the form required by the high-dimensional argument. -/
theorem Matched.near_chord {r : Vec h → ℝ} (H : Matched Q (residual Q r D) c)
    (hD : 0 < D) (hlt : D < 1) :
    avg Q (fun x => max (1 - R Q r x) 0 ^ 3) ≤ 3 * D * z Q r / 4 ∧
    -(3 * D * z Q r) / 4 ≤ w Q r ∧
    W Q r / z Q r ≤ 1 + 3 * D / (4 * (1 - D)) := by
  simpa only [recover hD, z, w, W] using
    H.near (sub_pos.mpr hlt) hD (sub_add_cancel 1 D)

end Cap
end Segments
