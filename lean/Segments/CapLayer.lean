-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.CapDefs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
namespace Cap

variable {h : ℕ} {Q : Set (Vec h)} {f : Vec h → ℝ} {T : ℝ}

/-- Normalized profile, before imposing any variance hypotheses. -/
structure Profile (Q : Set (Vec h)) (f : Vec h → ℝ) : Prop where
  body : Body Q
  meas : Measurable f
  nonneg : ∀ x ∈ Q, 0 ≤ f x
  peak : ∀ x ∈ Q, f x ≤ f 0
  mean : avg Q f = 1
  root : ∀ M ≤ f 0, ConcaveOn ℝ (Icc 0 M) (fun a => S Q f a ^ ((h : ℝ)⁻¹))

/-- Input from the chord and Berwald estimates. The peak supplies a uniform bound. -/
structure Data (Q : Set (Vec h)) (f : Vec h → ℝ) : Prop extends Profile Q f where
  pos : 0 < avg Q (fun x => (f x - 1) ^ 2)
  upper : avg Q (fun x => (f x - 1) ^ 2) ≤ (h : ℝ) / (h + 2)

theorem Profile.peak_nonneg (H : Profile Q f) : 0 ≤ f 0 := by
  obtain ⟨x, hx⟩ := H.body.full
  exact (H.nonneg x (interior_subset hx)).trans (H.peak x (interior_subset hx))

theorem Profile.vol_ne (H : Profile Q f) : volume.real Q ≠ 0 := by
  intro e
  simpa [avg, e] using H.mean

theorem Profile.S_zero (H : Profile Q f) : S Q f 0 = 1 := by
  have e : {x ∈ Q | 0 ≤ f x} = Q := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, H.nonneg x hx⟩⟩
  rw [S, e, div_self H.vol_ne]

theorem Profile.S_vanish (H : Profile Q f) {a : ℝ} (ha : f 0 < a) : S Q f a = 0 := by
  have e : {x ∈ Q | a ≤ f x} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => ha.not_ge (hx.2.trans (H.peak x hx.1))
  simp [S, e]

theorem S_nonneg (Q : Set (Vec h)) (f : Vec h → ℝ) (a : ℝ) : 0 ≤ S Q f a :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem Profile.S_antitone (H : Profile Q f) : Antitone (S Q f) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  exact measureReal_mono (fun _ hx => ⟨hx.1, hab.trans hx.2⟩)
    (measure_ne_top_of_subset (fun _ hx => hx.1) H.body.compact.measure_lt_top.ne)

theorem Profile.int_mul_S (H : Profile Q f) {k : ℝ → ℝ} (hk : IntegrableOn k (Ioc 0 T)) :
    IntegrableOn (fun a => k a * S Q f a) (Ioc 0 T) := by
  apply Integrable.mul_bdd hk H.S_antitone.measurable.aestronglyMeasurable (c := 1)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  rw [Real.norm_eq_abs, abs_of_nonneg (S_nonneg _ _ _)]
  exact (H.S_antitone ha.1.le).trans_eq H.S_zero

/-- Signed layer cake with a finite upper bound. Fubini uses the non-strict
level sets, so no continuity assumption on the distribution of f is needed. -/
theorem Profile.avg_layer (H : Profile Q f) (hT : f 0 ≤ T)
    {g k : ℝ → ℝ} (hg : ∀ a ∈ Icc 0 T, HasDerivAt g (k a) a)
    (hk : IntegrableOn k (Ioc 0 T)) :
    avg Q (fun x => g (f x)) = g 0 + ∫ a in Ioc 0 T, k a * S Q f a := by
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]; exact H.body.compact.measure_lt_top⟩
  let L : Vec h → ℝ → ℝ := fun x a => if a ≤ f x then k a else 0
  have hL : Integrable (Function.uncurry L)
      ((volume.restrict Q).prod (volume.restrict (Ioc 0 T))) := by
    have hm : MeasurableSet {p : Vec h × ℝ | p.2 ≤ f p.1} :=
      measurableSet_le measurable_snd (H.meas.comp measurable_fst)
    exact (Integrable.comp_snd hk (volume.restrict Q)).indicator hm
  have hleft (x : Vec h) (hx : x ∈ Q) :
      g (f x) = g 0 + ∫ a in Ioc 0 T, L x a := by
    have h0 := H.nonneg x hx
    have hb := (H.peak x hx).trans hT
    have he : L x = (Iic (f x)).indicator k := by
      ext a; simp [L, indicator]
    rw [he, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr hb,
      ← intervalIntegral.integral_of_le h0]
    have hi : IntervalIntegrable k volume 0 (f x) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr
        (hk.mono_set (Ioc_subset_Ioc_right hb))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) _ hi, add_sub_cancel]
    intro a ha
    rw [uIcc_of_le h0] at ha
    exact hg a ⟨ha.1, ha.2.trans hb⟩
  have hright (a : ℝ) :
      (∫ x in Q, L x a) / volume.real Q = k a * S Q f a := by
    have he : (fun x => L x a) = {x | a ≤ f x}.indicator (fun _ => k a) := by
      ext x; simp [L, indicator]
    rw [he, setIntegral_indicator (measurableSet_le measurable_const H.meas), setIntegral_const,
      smul_eq_mul, S]
    change volume.real {x ∈ Q | a ≤ f x} * k a / _ = _
    ring
  have hi : IntegrableOn (fun x => ∫ a in Ioc 0 T, L x a) Q := hL.integral_prod_left
  unfold avg
  rw [setIntegral_congr_fun H.body.compact.measurableSet hleft,
    integral_add (integrable_const (g 0)) hi,
    setIntegral_const, smul_eq_mul, integral_integral_swap (f := L) hL,
    add_div, mul_div_cancel_left₀ _ H.vol_ne, ← integral_div]
  exact congrArg (g 0 + ·) (integral_congr_ae (Filter.Eventually.of_forall hright))

theorem Profile.int_S (H : Profile Q f) (hT : f 0 ≤ T) : (∫ a in Ioc 0 T, S Q f a) = 1 := by
  have e := H.avg_layer hT (g := fun x => x) (k := fun _ => 1)
    (fun x _ => hasDerivAt_id' x) (integrableOn_const measure_Ioc_lt_top.ne)
  simpa only [zero_add, one_mul, H.mean] using e.symm

theorem Profile.int_id_S (H : Profile Q f) (hT : f 0 ≤ T) :
    2 * (∫ a in Ioc 0 T, a * S Q f a) - 1 = avg Q (fun x => (f x - 1) ^ 2) := by
  have hd : ∀ x ∈ Icc 0 T, HasDerivAt (fun a => (a - 1) ^ 2) (2 * x - 2) x := by
    intro x _
    convert ((hasDerivAt_id' x).sub_const 1).pow 2 using 1
    norm_num; ring
  rw [H.avg_layer hT (k := fun a => 2 * a - 2) hd
    (Continuous.integrableOn_Icc (by fun_prop) |>.mono_set Ioc_subset_Icc_self)]
  have hi := H.int_mul_S (T := T) (k := fun a => a)
    (continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hs : IntegrableOn (S Q f) (Ioc 0 T) := by
    simpa only [one_mul] using H.int_mul_S (T := T) (k := fun _ => 1)
      (integrableOn_const measure_Ioc_lt_top.ne)
  simp_rw [sub_mul, mul_assoc]
  rw [integral_sub (hi.const_mul 2) (hs.const_mul 2), integral_const_mul, integral_const_mul,
    H.int_S hT]
  ring

end Cap
end Segments
