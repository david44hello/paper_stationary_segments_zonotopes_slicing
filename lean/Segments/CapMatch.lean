-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapLayer
public import Segments.CapCross
public import Segments.CapLaw

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Cap

variable {h : ℕ} {Q : Set (Vec h)} {f : Vec h → ℝ} {c T : ℝ}

/-- A parameter matched to genuine chord data, with no comparison assumed. -/
structure Matched (Q : Set (Vec h)) (f : Vec h → ℝ) (c : ℝ) : Prop where
  dim : 2 ≤ h
  data : Data Q f
  param : c ∈ Ioc 0 1
  variance : v h c = avg Q (fun x => (f x - 1) ^ 2)

theorem exists_matched (hh : 2 ≤ h) (H : Data Q f) : ∃ c, Matched Q f c := by
  obtain ⟨c, hc, e⟩ := exists_match h H.pos H.upper
  exact ⟨c, hh, H, hc, e⟩

def diff (Q : Set (Vec h)) (f : Vec h → ℝ) (c a : ℝ) := S Q f a - survival h c a

theorem Matched.param' (H : Matched Q f c) : c ∈ Icc 0 1 := Ioc_subset_Icc_self H.param

theorem Profile.int_mul_diff (H : Profile Q f) (c : ℝ) {k : ℝ → ℝ} (hk : IntegrableOn k (Ioc 0 T)) :
    IntegrableOn (fun a => k a * diff Q f c a) (Ioc 0 T) := by
  simp_rw [diff, mul_sub]
  exact (H.int_mul_S hk).sub (int_mul_survival h c hk)

theorem Profile.integral_mul_diff (H : Profile Q f) (c : ℝ) {k : ℝ → ℝ} (hk : IntegrableOn k (Ioc 0 T)) :
    (∫ a in Ioc 0 T, k a * diff Q f c a) =
      (∫ a in Ioc 0 T, k a * S Q f a) - ∫ a in Ioc 0 T, k a * survival h c a := by
  simp_rw [diff, mul_sub]
  exact integral_sub (H.int_mul_S hk) (int_mul_survival h c hk)

theorem Matched.balance (H : Matched Q f c) (hf : f 0 ≤ T) (hp : 1 / P h c ≤ T) :
    Balance (diff Q f c) T := by
  have hi : IntegrableOn (fun a : ℝ => a) (Ioc 0 T) :=
    continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hu : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 T) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine ⟨?_, H.data.int_mul_diff c hi, ?_, ?_⟩
  · simpa only [one_mul] using H.data.int_mul_diff c hu
  · simpa only [one_mul, H.data.int_S hf, int_survival h H.param' hp, sub_self] using
      H.data.integral_mul_diff c hu
  · rw [H.data.integral_mul_diff c hi]
    linarith [H.data.int_id_S hf, int_id_survival h H.param' hp, H.variance]

/-- A positive difference at y forces a nonnegative difference to its left.
The point y is in the support even if the peak is below the cap cutoff. -/
theorem Profile.left_of_pos (H : Profile Q f) (hh : 0 < h) (hc : c ∈ Icc 0 1)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ 1 / P h c) (hpos : 0 < diff Q f c y) : 0 ≤ diff Q f c x := by
  have hy0 := hx.trans hxy
  have hyf : y ≤ f 0 := by
    by_contra! h
    rw [diff, H.S_vanish h] at hpos
    exact (survival_nonneg _ hc y).not_gt (sub_pos.mp hpos)
  have hn : h ≠ 0 := hh.ne'
  have hsy : 1 - m h c * y ≤ S Q f y ^ ((h : ℝ)⁻¹) := by
    rw [diff, survival_on h ⟨hy0.le, hy⟩] at hpos
    have hr := Real.rpow_le_rpow (pow_nonneg (base_nonneg h hc hy) h)
      (sub_pos.mp hpos).le (by positivity : 0 ≤ (h : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (base_nonneg h hc hy) hn] at hr
  have hs := (H.root y hyf).neg.secant_mono (left_mem_Icc.mpr hy0.le)
    (show x ∈ Icc 0 y from ⟨hx.le, hxy.le⟩) (right_mem_Icc.mpr hy0.le)
    hx.ne' hy0.ne' hxy.le
  simp only [Pi.neg_apply, H.S_zero, Real.one_rpow, sub_zero] at hs
  have he : (- (S Q f x ^ ((h : ℝ)⁻¹)) - -1) / x ≤ m h c :=
    hs.trans ((div_le_iff₀ hy0).mpr (by linarith))
  have hsx : 1 - m h c * x ≤ S Q f x ^ ((h : ℝ)⁻¹) := by
    linarith [(div_le_iff₀ hx).mp he]
  rw [diff, survival_on h ⟨hx.le, hxy.le.trans hy⟩, sub_nonneg]
  have hr := pow_le_pow_left₀ (base_nonneg h hc (hxy.le.trans hy)) hsx h
  rwa [Real.rpow_inv_natCast_pow (S_nonneg _ _ _) hn] at hr

/-- The supremum uses strict positivity, avoiding isolated zeros at the endpoint. -/
theorem Profile.crossing (H : Profile Q f) (hh : 0 < h) (hc : c ∈ Icc 0 1) :
    ∃ t ∈ Icc 0 (1 / P h c),
      (∀ x : ℝ, 0 < x → x < t → 0 ≤ diff Q f c x) ∧
      (∀ x : ℝ, t < x → x ≤ 1 / P h c → diff Q f c x ≤ 0) := by
  let A := {y : ℝ | y ∈ Icc 0 (1 / P h c) ∧ (y = 0 ∨ 0 < diff Q f c y)}
  have h0 : (0 : ℝ) ∈ A := ⟨left_mem_Icc.mpr (cut_pos h hc).le, Or.inl rfl⟩
  have hb : BddAbove A := ⟨1 / P h c, fun _ hy => hy.1.2⟩
  have hs : 0 ≤ sSup A := le_csSup hb h0
  refine ⟨sSup A, ⟨hs, csSup_le ⟨0, h0⟩ (fun _ hy => hy.1.2)⟩, ?_, ?_⟩
  · intro x hx hxt
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hxt
    exact H.left_of_pos hh hc hx hxy hy.1.2 (hy.2.resolve_left (hx.trans hxy).ne')
  · intro x htx hx
    by_contra! hp
    exact htx.not_ge (le_csSup hb (show x ∈ A from ⟨⟨hs.trans htx.le, hx⟩, Or.inr hp⟩))

namespace Matched

theorem peak (H : Matched Q f c) : 1 / P h c ≤ f 0 := by
  by_contra! hf
  obtain ⟨t, _, hl, hr⟩ := H.data.crossing (by have := H.dim; omega) H.param'
  have he := (H.balance hf.le le_rfl).eq_zero (t := t)
    (fun _ hx => hl _ hx.1) (fun _ hx ht => hr _ ht hx.2)
  have hsub : Ioo (f 0) (1 / P h c) ⊆ Ioc 0 (1 / P h c) :=
    fun _ hx => ⟨H.data.peak_nonneg.trans_lt hx.1, hx.2.le⟩
  obtain ⟨x, hx, heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hf)).ne'
    (ae_restrict_of_ae_restrict_of_subset hsub he)
  have hm : 0 < m h c := mul_pos H.param.1 (P_pos h H.param')
  have hmx : m h c * x < 1 := (mul_lt_mul_of_pos_left hx.2 hm).trans_le
    ((m_mul_cut h H.param').le.trans H.param.2)
  rw [diff, H.data.S_vanish hx.1, survival_on h (Ioc_subset_Icc_self (hsub hx))] at heq
  exact (pow_pos (sub_pos.mpr hmx) h).ne (sub_eq_zero.mp heq)

theorem compare (H : Matched Q f c) {g k : ℝ → ℝ}
    (hg : ∀ a ∈ Icc 0 (f 0), HasDerivAt g (k a) a) (hk : ConvexOn ℝ (Ici 0) k) :
    expect h c g ≤ avg Q (fun x => g (f x)) := by
  have hi := int_of_convex hk H.data.peak_nonneg
  rw [H.data.avg_layer le_rfl hg hi, expect_layer h H.param' H.peak hg hi,
    add_le_add_iff_left, ← sub_nonneg, ← H.data.integral_mul_diff c hi]
  obtain ⟨t, ht, hl, hr⟩ := H.data.crossing (by have := H.dim; omega) H.param'
  refine (H.balance le_rfl H.peak).convex ht (fun _ hx => hl _ hx.1)
    (fun _ _ => hr _) ?_ hk (H.data.int_mul_diff c hi)
  intro x _ hx
  rw [diff, survival_off h hx, sub_zero]
  exact S_nonneg _ _ _

end Matched
end Cap
end Segments
