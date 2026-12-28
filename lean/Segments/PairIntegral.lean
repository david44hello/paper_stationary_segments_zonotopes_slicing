-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PairTransport

@[expose] public section
noncomputable section
namespace Segments
namespace Pair

set_option autoImplicit false
open Set MeasureTheory Filter Topology

/-! Change of variables on the differentiability set and integration on a ray. -/

variable {n : ℕ} {L p b e x : ℝ} {R m : ℝ → ℝ}

/-- A signed comparison by an injective matching. A null set removed from
the domain of T need not have null image. All unused image points already
have the right sign, so the one-sided conclusion still follows. -/
theorem integral_nonpos_of_pairing {D S : Set ℝ} {F T : ℝ → ℝ}
    (hD : MeasurableSet D) (hS : MeasurableSet S) (hSD : S ⊆ D)
    (hF : IntegrableOn F D) (hrest : ∀ x ∈ D \ S, F x ≤ 0)
    (hi : InjOn T S) (hm : MapsTo T S (D \ S))
    (hd : ∀ᵐ x ∂volume.restrict S, HasDerivAt T (deriv T x) x)
    (hp : ∀ x ∈ S, HasDerivAt T (deriv T x) x → F x + |deriv T x| * F (T x) ≤ 0) :
    (∫ x in D, F x) ≤ 0 := by
  rw [ae_restrict_iff' hS] at hd
  obtain ⟨N, hN, hNm, hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp hd)
  let A := S \ N
  have hA : MeasurableSet A := hS.diff hNm
  have hAS : A ⊆ S := sdiff_subset
  have hsa : S =ᵐ[volume] A := by
    have hnull : ∀ᵐ x : ℝ, x ∉ N := by simpa [ae_iff] using hNz
    filter_upwards [hnull] with x hx
    simp [A, hx]
  have hder (x : ℝ) (hx : x ∈ A) : HasDerivAt T (deriv T x) x := by
    by_contra h
    exact hx.2 (hN (show ¬(x ∈ S → HasDerivAt T (deriv T x) x) from fun hk => h (hk hx.1)))
  have hder' (x : ℝ) (hx : x ∈ A) : HasDerivWithinAt T (deriv T x) A x :=
    (hder x hx).hasDerivWithinAt
  have hsub : T '' A ⊆ D \ S := image_subset_iff.mpr (hm.mono_left hAS)
  have hrest' : 0 ≤ᵐ[volume.restrict (D \ S)] (fun x => -F x) := by
    filter_upwards [ae_restrict_mem (hD.diff hS)] with x hx using neg_nonneg.mpr (hrest x hx)
  have hmono := setIntegral_mono_set (hF.mono_set sdiff_subset).neg hrest'
    (Eventually.of_forall hsub)
  change (∫ x in T '' A, -F x) ≤ ∫ x in D \ S, -F x at hmono
  rw [integral_neg, integral_neg, neg_le_neg_iff] at hmono
  have hI := (integrableOn_image_iff_integrableOn_abs_deriv_smul hA hder' (hi.mono hAS) F).mp
    (hF.mono_set (hsub.trans sdiff_subset))
  have hpair : (∫ x in A, F x) + (∫ x in T '' A, F x) ≤ 0 := by
    rw [integral_image_eq_integral_abs_deriv_smul hA hder' (hi.mono hAS),
      ← integral_add (hF.mono_set (hAS.trans hSD)) hI]
    exact setIntegral_nonpos hA fun x hx => hp x hx.1 (hder x hx)
  rw [setIntegral_sdiff hS hF hSD, setIntegral_congr_set hsa] at hmono
  linarith only [hmono, hpair]

theorem Ray.mate_mapsTo (h : Ray L p R m) (he : 0 < e) (hB : b + B n e ≤ R 0) :
    MapsTo (mate n b e R) (band L b e R) (Ioo 0 L \ band L b e R) := by
  intro x hx
  obtain ⟨hy, h₂⟩ := mate_spec h.concave he hB hx
  refine ⟨⟨hy.1, hy.2.trans hx.1.2⟩, fun h' => ?_⟩
  have hg := (g_mem n he hx.2).1
  exact (sub_pos.mp h'.2.1).not_ge (h₂.symm ▸ (le_add_of_nonneg_right hg.le))

/-- A general cost majorant. Its only obligation on the possible outer
tail is to bound the original contribution there. -/
theorem Ray.integral_le_of_majorant (h : Ray L p R m) (hn : 2 ≤ n) (he : 0 < e)
    (hB : b + B n e ≤ R 0) {C : ℝ → ℝ}
    (hF : IntegrableOn (signed n b R m) (Ioo 0 L)) (hC : IntegrableOn C (Ioo 0 L))
    (hrest : ∀ x ∈ Ioo 0 L \ band L b e R, signed n b R m x ≤ C x)
    (hinner : ∀ x ∈ Ioo 0 L, b < R x → 0 ≤ C x)
    (houter : ∀ x ∈ band L b e R, x^(n-2) * (p^2 * e^3 * Phi n ((b - R x)/e)) ≤ C x) :
    (∫ x in Ioo 0 L, signed n b R m x) ≤ ∫ x in Ioo 0 L, C x := by
  rw [← sub_nonpos, ← integral_sub hF hC]
  refine integral_nonpos_of_pairing measurableSet_Ioo (isOpen_band h.concave b e).measurableSet
    (fun _ hx => hx.1) (hF.sub hC) (fun x hx => sub_nonpos.mpr (hrest x hx))
    (h.mate_strictAntiOn he hB).injOn (h.mate_mapsTo he hB) (h.ae_mate_deriv he hB) ?_
  intro x hx hd
  have hi := (h.mate_mapsTo he hB hx).1
  have hpos := hinner _ hi (by
    rw [(mate_spec h.concave he hB hx).2]
    exact lt_add_of_pos_right _ (g_mem n he hx.2).1)
  have hpair := (h.paired_bound hn he hB hx hd).trans (houter x hx)
  linarith only [hpair, mul_nonneg (abs_nonneg (deriv (mate n b e R) x)) hpos]

/-- Boundedness near both endpoints follows from the same chord geometry. -/
theorem Ray.abs_m (h : Ray L p R m) (hx : x ∈ Ioo 0 L) :
    |m x| ≤ |m L| + p * (R 0 - R L) := by
  have hL := hx.1.trans hx.2
  have hr : x / L ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1.le hL.le, (div_le_one hL).mpr hx.2.le⟩
  have hu := chord_at_ratio h.plus (right_mem_Ioc.mpr hL) hr (div_mul_cancel₀ _ hL.ne')
  have hv := chord_at_ratio h.minus (right_mem_Ioc.mpr hL) hr (div_mul_cancel₀ _ hL.ne')
  rw [h.zero] at hu hv
  have hx' := mul_le_mul_of_nonneg_left
    (h.anti (left_mem_Icc.mpr hL.le) (Ioo_subset_Icc_self hx) hx.1.le) h.pos.le
  have h₁ := mul_le_mul_of_nonneg_left
    (h.anti (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) hL.le) h.pos.le
  have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr h₁) hr.2
  have h₃ : |x/L*m L| ≤ |m L| := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hr.2
  obtain ⟨h₄, h₅⟩ := abs_le.mp h₃
  rw [abs_le]
  constructor <;> linarith only [hu, hv, hx', h₂, h₄, h₅]

theorem Ray.integrable_signed (h : Ray L p R m) (n : ℕ) (b : ℝ) :
    IntegrableOn (signed n b R m) (Ioo 0 L) := by
  have hc : ContinuousOn (signed n b R m) (Ioo 0 L) :=
    (continuousOn_id.pow _).mul ((continuousOn_const.sub (continuous_interior h.concave)).mul
      (h.continuous_m.pow 2))
  let C := L^(n-2) * ((|b - R 0| + |b - R L|) * (|m L| + p * (R 0 - R L))^2)
  have hC : IntegrableOn (fun _ => C) (Ioo 0 L) := integrableOn_const
  refine Integrable.mono' hC (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hL := (hx.1.trans hx.2).le
  have ha := h.anti (left_mem_Icc.mpr hL) (Ioo_subset_Icc_self hx) hx.1.le
  have hb := h.anti (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hL) hx.2.le
  have hw : |b - R x| ≤ |b - R 0| + |b - R L| := by
    rw [abs_le]
    constructor <;> linarith only [ha, hb, neg_le_abs (b - R 0), le_abs_self (b - R L),
      abs_nonneg (b - R 0), abs_nonneg (b - R L)]
  rw [Real.norm_eq_abs, signed, abs_mul, abs_pow, abs_of_pos hx.1, abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ hx.1.le hx.2.le _)
    (mul_le_mul hw (pow_le_pow_left₀ (abs_nonneg _) (h.abs_m hx) 2)
      (by positivity) (by positivity)) (by positivity) (pow_nonneg hL _)

end Pair
end Segments
