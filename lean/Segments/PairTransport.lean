-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PairMidpoint

@[expose] public section
noncomputable section
namespace Segments
namespace Pair

set_option autoImplicit false
open Set MeasureTheory Filter Topology

/-! A radial profile may have a plateau at its maximum or a jump at the boundary.
We compare finite secants, then take right limits wherever the radius map is
differentiable. No hypothesis on the differentiability of the profile is needed. -/

variable {n : ℕ} {L p b e x z w : ℝ} {R m : ℝ → ℝ}

/-- Hypotheses on a ray, in units where the physical half length is p R. -/
structure Ray (L p : ℝ) (R m : ℝ → ℝ) : Prop where
  pos : 0 < p
  anti : AntitoneOn R (Icc 0 L)
  plus : ConcaveOn ℝ (Icc 0 L) (fun x => p * R x + m x)
  minus : ConcaveOn ℝ (Icc 0 L) (fun x => p * R x - m x)
  zero : m 0 = 0

theorem Ray.concave (h : Ray L p R m) : ConcaveOn ℝ (Icc 0 L) R := by
  have hp := h.pos
  apply ((h.plus.add h.minus).smul (by positivity : 0 ≤ (2*p)⁻¹)).congr
  intro y _
  simp only [Pi.add_apply, smul_eq_mul]
  field_simp
  ring

theorem continuous_interior (hR : ConcaveOn ℝ (Icc 0 L) R) : ContinuousOn R (Ioo 0 L) := by
  simpa only [interior_Icc] using hR.continuousOn_interior

theorem Ray.continuous_m (h : Ray L p R m) : ContinuousOn m (Ioo 0 L) := by
  apply ((continuous_interior h.plus).sub (continuousOn_const.mul
    (continuous_interior h.concave) (f := fun _ => p))).congr
  intro y _
  simp

/-- The open set of outer radii actually being paired. -/
def band (L b e : ℝ) (R : ℝ → ℝ) : Set ℝ :=
  {x | x ∈ Ioo 0 L ∧ b - R x ∈ Ioo 0 e}

theorem isOpen_band (hR : ConcaveOn ℝ (Icc 0 L) R) (b e : ℝ) : IsOpen (band L b e R) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hc := (continuous_interior hR).continuousAt (isOpen_Ioo.mem_nhds hx.1)
  exact inter_mem (isOpen_Ioo.mem_nhds hx.1) ((hc.const_sub b) (isOpen_Ioo.mem_nhds hx.2))

theorem strict_drop (hR : ConcaveOn ℝ (Icc 0 L) R) (hx : x ∈ Ioc 0 L)
    (hz : z ≤ L) (hxz : x < z) (h : R x < R 0) : R z < R x := by
  have hs := hR.slope_anti_adjacent (left_mem_Icc.mpr (hx.1.le.trans hx.2))
    ⟨(hx.1.trans hxz).le, hz⟩ hx.1 hxz
  have ht := hs.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hx.1))
  exact sub_neg.mp (neg_of_div_neg_left ht (sub_pos.mpr hxz).le)

/-- In particular the minimum level cannot occur in the open interval. -/
theorem interior_gt_min (hR : ConcaveOn ℝ (Icc 0 L) R) (hx : x ∈ Ioo 0 L)
    (hw : w < R 0) (hL : w ≤ R L) : w < R x := by
  by_contra! h
  exact (strict_drop hR ⟨hx.1, hx.2.le⟩ le_rfl hx.2 (h.trans_lt hw)).not_ge (h.trans hL)

/-- Existence uses IVT on a closed interval strictly inside the ray. -/
theorem level_exists (hR : ConcaveOn ℝ (Icc 0 L) R)
    (hx : x ∈ Ioo 0 L) (hw : w ∈ Ioo (R x) (R 0)) :
    ∃ y ∈ Ioo 0 x, R y = w := by
  let r := (R 0 - w) / (R 0 - R x)
  have hpos := sub_pos.mpr (hw.1.trans hw.2)
  have hr : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hw.2) hpos, (div_lt_one hpos).mpr (sub_lt_sub_left hw.1 _)⟩
  have hxr := mul_lt_of_lt_one_left hx.1 hr.2
  have h0 := mul_pos hr.1 hx.1
  have hrw := chord_at_ratio hR ⟨hx.1, hx.2.le⟩ (Ioo_subset_Icc_self hr) rfl
  have hr' : r * (R 0 - R x) = R 0 - w := div_mul_cancel₀ _ hpos.ne'
  have hw' : w ≤ R (r*x) := by nlinarith only [hrw, hr']
  have hc : ContinuousOn R (Icc (r*x) x) := (continuous_interior hR).mono fun y hy =>
    ⟨h0.trans_le hy.1, hy.2.trans_lt hx.2⟩
  obtain ⟨y, hy, hyw⟩ := intermediate_value_Icc' hxr.le hc (show w ∈ _ from ⟨hw.1.le, hw'⟩)
  refine ⟨y, ⟨h0.trans_le hy.1, hy.2.lt_of_ne ?_⟩, hyw⟩
  rintro rfl
  exact hw.1.ne hyw

theorem level_unique (hR : ConcaveOn ℝ (Icc 0 L) R) (hx : x ∈ Ioc 0 L)
    (hz : z ∈ Ioc 0 L) (hw : R x < R 0) (heq : R x = R z) : x = z := by
  rcases lt_trichotomy x z with h|h|h
  · exact (heq.not_gt (strict_drop hR hx hz.2 h hw)).elim
  · exact h
  · exact (heq.not_lt (strict_drop hR hz hx.2 h (heq ▸ hw))).elim

/-- A choice of inner radius. Values outside the paired region are irrelevant. -/
def mate (n : ℕ) (b e : ℝ) (R : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ y ∈ Ioo 0 x, R y = b + g n e (b - R x) then h.choose else 0

theorem mate_spec (hR : ConcaveOn ℝ (Icc 0 L) R) (he : 0 < e) (hB : b + B n e ≤ R 0)
    (hx : x ∈ band L b e R) :
    mate n b e R x ∈ Ioo 0 x ∧ R (mate n b e R x) = b + g n e (b - R x) := by
  have hg := g_mem n he hx.2
  have hw := level_exists hR hx.1 (show b + g n e (b - R x) ∈ Ioo (R x) (R 0) from
    ⟨(sub_pos.mp hx.2.1).trans (lt_add_of_pos_right _ hg.1), (add_lt_add_right hg.2 b).trans_le hB⟩)
  rw [mate, dite_eq_left hw]
  exact hw.choose_spec

theorem deficit_strictMonoOn (hR : ConcaveOn ℝ (Icc 0 L) R)
    (hb : b < R 0) (e : ℝ) : StrictMonoOn (fun x => b - R x) (band L b e R) := by
  intro x hx z hz h
  exact sub_lt_sub_left (strict_drop hR ⟨hx.1.1, hx.1.2.le⟩ hz.1.2.le h
    ((sub_pos.mp hx.2.1).trans hb)) _

theorem Ray.mate_strictAntiOn (h : Ray L p R m) (he : 0 < e) (hB : b + B n e ≤ R 0) :
    StrictAntiOn (mate n b e R) (band L b e R) := by
  intro x hx z hz hxz
  have hb := (lt_add_of_pos_right _ (B_pos n he)).trans_le hB
  have hlt := g_strictMonoOn n he (Ioo_subset_Icc_self hx.2) (Ioo_subset_Icc_self hz.2)
    (deficit_strictMonoOn h.concave hb e hx hz hxz)
  obtain ⟨hxi, hxR⟩ := mate_spec h.concave he hB hx
  obtain ⟨hzi, hzR⟩ := mate_spec h.concave he hB hz
  by_contra! hh
  have hu := h.anti ⟨hxi.1.le, (hxi.2.trans hx.1.2).le⟩ ⟨hzi.1.le, (hzi.2.trans hz.1.2).le⟩ hh
  rw [hxR, hzR] at hu
  exact hlt.not_ge (le_of_add_le_add_left hu)

/-- The finite-difference version of the Jacobian bound. -/
theorem Ray.mate_secant (h : Ray L p R m) (he : 0 < e) (hB : b + B n e ≤ R 0)
    (hx : x ∈ band L b e R) (hz : z ∈ band L b e R) (hxz : x < z) :
    slope (g n e) (b - R x) (b - R z) ≤ slope (-(mate n b e R)) x z := by
  have hb := (lt_add_of_pos_right _ (B_pos n he)).trans_le hB
  have ha := deficit_strictMonoOn h.concave hb e hx hz hxz
  have hlt := h.mate_strictAntiOn he hB hx hz hxz
  obtain ⟨hxi, hxR⟩ := mate_spec h.concave he hB hx
  obtain ⟨hzi, hzR⟩ := mate_spec h.concave he hB hz
  have hi := h.concave.slope_anti_adjacent
    ⟨hzi.1.le, (hzi.2.trans hz.1.2).le⟩ (Ioo_subset_Icc_self hx.1) hlt hxi.2
  have ho := h.concave.slope_anti_adjacent
    ⟨hxi.1.le, (hxi.2.trans hx.1.2).le⟩ (Ioo_subset_Icc_self hz.1) hxi.2 hxz
  have hsec := (div_le_div_iff₀ (sub_pos.mpr hxz) (sub_pos.mpr hlt)).mp (ho.trans hi)
  rw [hxR, hzR] at hsec
  rw [slope_def_field, slope_def_field, Pi.neg_apply, Pi.neg_apply,
    div_le_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr hxz)]
  linarith only [hsec]

/-- The required Jacobian inequality at every differentiability point. -/
theorem Ray.mate_deriv_le (h : Ray L p R m) (he : 0 < e) (hB : b + B n e ≤ R 0)
    (hx : x ∈ band L b e R) {d : ℝ} (hd : HasDerivAt (mate n b e R) d x) :
    deriv (g n e) (b - R x) ≤ -d := by
  have hn : band L b e R ∈ 𝓝[>] x :=
    nhdsWithin_le_nhds ((isOpen_band h.concave b e).mem_nhds hx)
  have hb := (lt_add_of_pos_right _ (B_pos n he)).trans_le hB
  have ht : Tendsto (fun z => b - R z) (𝓝[>] x) (𝓝[>] (b - R x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc := (continuous_interior h.concave).continuousAt (isOpen_Ioo.mem_nhds hx.1)
    refine ⟨(hc.const_sub b).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hn, self_mem_nhdsWithin] with z hz hxz using
      deficit_strictMonoOn h.concave hb e hx hz hxz
  have hg := (g_deriv n he hx.2).differentiableAt.hasDerivAt
  refine le_of_tendsto_of_tendsto
    ((hasDerivAt_iff_tendsto_slope_left_right.mp hg).2.comp ht)
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd.neg).2 ?_
  filter_upwards [hn, self_mem_nhdsWithin] with z hz hxz using h.mate_secant he hB hx hz hxz

theorem Ray.ae_mate_deriv (h : Ray L p R m) (he : 0 < e) (hB : b + B n e ≤ R 0) :
    ∀ᵐ x ∂volume.restrict (band L b e R),
      HasDerivAt (mate n b e R) (deriv (mate n b e R) x) x := by
  have ho := isOpen_band h.concave b e
  have ha := (h.mate_strictAntiOn he hB).antitoneOn.neg
  filter_upwards [ae_restrict_mem ho.measurableSet,
    ha.ae_differentiableWithinAt ho.measurableSet] with x hx hd
  have h' : DifferentiableAt ℝ (-(mate n b e R)) x := hd.differentiableAt (ho.mem_nhds hx)
  exact (neg_neg (mate n b e R) ▸ h'.neg : DifferentiableAt ℝ (mate n b e R) x).hasDerivAt

theorem Ray.ae_jacobian (h : Ray L p R m) (he : 0 < e) (hB : b + B n e ≤ R 0) :
    ∀ᵐ x ∂volume.restrict (band L b e R),
      deriv (g n e) (b - R x) ≤ |deriv (mate n b e R) x| := by
  filter_upwards [ae_restrict_mem (isOpen_band h.concave b e).measurableSet,
    h.ae_mate_deriv he hB] with x hx hd
  exact (h.mate_deriv_le he hB hx hd).trans (neg_le_abs _)

/-- The signed integrand at one radius, including the polar weight. -/
def signed (n : ℕ) (b : ℝ) (R m : ℝ → ℝ) (x : ℝ) := x^(n-2) * ((b - R x) * m x^2)

theorem Ray.paired_bound (h : Ray L p R m) (hn : 2 ≤ n) (he : 0 < e)
    (hB : b + B n e ≤ R 0) (hx : x ∈ band L b e R) {d : ℝ}
    (hd : HasDerivAt (mate n b e R) d x) :
    signed n b R m x + |d| * signed n b R m (mate n b e R x) ≤
      x^(n-2) * (p^2 * e^3 * Phi n ((b - R x)/e)) := by
  obtain ⟨hy, h₂⟩ := mate_spec h.concave he hB hx
  let r := mate n b e R x / x
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hy.1 hx.1.1, (div_le_one hx.1.1).mpr hy.2.le⟩
  have hxy : r * x = mate n b e R x := div_mul_cancel₀ _ hx.1.1.ne'
  have hm := midpoint h.concave h.plus h.minus h.zero h.pos he hx.2 hB
    ⟨hx.1.1, hx.1.2.le⟩ hr hxy (sub_sub_cancel b (R x)).symm h₂
  have hK := (h.mate_deriv_le he hB hx hd).trans (neg_le_abs _)
  have hw := weighted_cost hn he hx.2 hx.1.1 hr hxy hm.1 hm.2 hK
  unfold signed
  rw [h₂]
  exact le_trans (le_of_eq (by ring)) hw

end Pair
end Segments
