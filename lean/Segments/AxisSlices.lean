-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisLaw
public import Segments.ChordStats
public import Segments.Berwald

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

/-! Slices of a three-dimensional convex body. Each power of the concave
weight contributes one power in the comparison with the endpoint cone. -/

open scoped Pointwise ENNReal
abbrev Space := Vec 3

structure Weight (Q : Set Space) (L : Space → ℝ) (M : ℝ) : Prop where
  body : Body Q
  conc : ConcaveOn ℝ Q L
  mem : ∀ x ∈ Q, L x ∈ Icc 0 M
  even : ∀ x ∈ Q, L (-x) = L x
  meas : Measurable L

variable {Q : Set Space} {L : Space → ℝ} {M : ℝ}

theorem Weight.image (h : Weight Q L M) (A : Space ≃ₗ[ℝ] Space) :
    Weight (A '' Q) (fun x => L (A.symm x)) M where
  body := h.body.linear_image A
  conc := by
    refine ⟨(h.body.linear_image A).convex, ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    simpa only [map_add, map_smul, LinearEquiv.symm_apply_apply] using
      h.conc.2 hx hy ha hb hab
  mem := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using h.mem x hx
  even := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using h.even x hx
  meas := h.meas.comp A.symm.toContinuousLinearEquiv.continuous.measurable

def pt (w : ℝ) (x : Plane) : Space := Fin.cons w x

@[simp] theorem pt_zero (w : ℝ) (x : Plane) : pt w x 0 = w := rfl
@[simp] theorem pt_succ (w : ℝ) (x : Plane) (i : Fin 2) : pt w x i.succ = x i := by
  simp [pt]

theorem pt_add (a b w z : ℝ) (x y : Plane) :
    pt (a*w+b*z) (a • x + b • y) = a • pt w x + b • pt z y := by
  ext i
  cases i using Fin.cases <;> simp

theorem pt_neg (w : ℝ) (x : Plane) : pt (-w) (-x) = -pt w x := by
  ext i
  cases i using Fin.cases <;> simp

theorem pt_cont (w : ℝ) : Continuous (pt w) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp <;> fun_prop

def slice (Q : Set Space) (w : ℝ) := pt w ⁻¹' Q

theorem slice_compact (hQ : Body Q) (w : ℝ) : IsCompact (slice Q w) := by
  have he : slice Q w = (fun x : Space => x ∘ Fin.succ) ''
      (Q ∩ {x : Space | x 0 = w}) := by
    ext x
    constructor
    · intro hx
      exact ⟨pt w x, ⟨hx,rfl⟩, by ext i; simp⟩
    rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    change y 0 = w at hy'
    have he : pt w (y ∘ Fin.succ) = y := by
      ext i
      cases i using Fin.cases <;> simp [hy']
    rwa [slice, mem_preimage, he]
  rw [he]
  exact (hQ.compact.inter_right (isClosed_eq (continuous_apply _) continuous_const)).image
    (continuous_pi fun _ => continuous_apply _)

theorem slice_convex (hQ : Body Q) (w : ℝ) : Convex ℝ (slice Q w) := by
  intro x hx y hy a b ha hb hab
  change pt w _ ∈ Q
  have h := hQ.convex (show pt w x ∈ Q from hx) (show pt w y ∈ Q from hy) ha hb hab
  rwa [← pt_add, ← add_mul, hab, one_mul] at h

def fiber (Q : Set Space) (L : Space → ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  ∫ x in slice Q w, L (pt w x)^n

def density (Q : Set Space) (L : Space → ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  2 / volume.real Q * fiber Q L n w

theorem Weight.fiber_int (h : Weight Q L M) (n : ℕ) (w : ℝ) :
    IntegrableOn (fun x => L (pt w x)^n) (slice Q w) := by
  have hs := slice_compact h.body w
  apply IntegrableOn.of_bound hs.measure_lt_top
    (((h.meas.comp (pt_cont w).measurable).pow_const n).aestronglyMeasurable) (M^n)
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  have hm := h.mem (pt w x) hx
  rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (pow_nonneg hm.1 _)]
  exact pow_le_pow_left₀ hm.1 hm.2 _

theorem Weight.fiber_nonneg (h : Weight Q L M) (n : ℕ) (w : ℝ) :
    0 ≤ fiber Q L n w :=
  setIntegral_nonneg (slice_compact h.body w).measurableSet
    fun x hx => pow_nonneg (h.mem (pt w x) hx).1 _

theorem Weight.density_nonneg (h : Weight Q L M) (n : ℕ) (w : ℝ) :
    0 ≤ density Q L n w :=
  mul_nonneg (div_nonneg (by norm_num) measureReal_nonneg) (h.fiber_nonneg n w)

theorem fiber_indicator (hQ : Body Q) (L : Space → ℝ) (n : ℕ) (w : ℝ) :
    fiber Q L n w = ∫ x : Plane, Q.indicator (fun y => L y^n) (pt w x) := by
  rw [fiber, ← integral_indicator (slice_compact hQ w).measurableSet]
  rfl

theorem Weight.fiber_even (h : Weight Q L M) (n : ℕ) (w : ℝ) :
    fiber Q L n (-w) = fiber Q L n w := by
  rw [fiber_indicator h.body, fiber_indicator h.body,
    ← integral_neg_eq_self (fun x => Q.indicator _ (pt (-w) x))]
  apply integral_congr_ae
  filter_upwards with x
  rw [pt_neg]
  by_cases hx : pt w x ∈ Q
  · rw [indicator_of_mem ((h.body.symm _).mp hx), indicator_of_mem hx, h.even _ hx]
  rw [indicator_of_notMem (mt (h.body.symm _).mpr hx), indicator_of_notMem hx]

theorem Weight.fiber_fubini (h : Weight Q L M) (n : ℕ) {A : ℝ → ℝ} (hA : Continuous A) :
    Integrable (fun w => fiber Q L n w * A w) ∧
    (∫ x in Q, L x^n * A (x 0)) = ∫ w, fiber Q L n w * A w := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have he : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure Plane))
      volume := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have heq (w : ℝ) (x : Plane) : e (w,x) = pt w x := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, pt]
  have hi : IntegrableOn (fun x => L x^n) Q := by
    apply IntegrableOn.of_bound h.body.compact.measure_lt_top
      ((h.meas.pow_const n).aestronglyMeasurable) (M^n)
    filter_upwards [ae_restrict_mem h.body.compact.measurableSet] with x hx
    have hm := h.mem x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hm.1 _)]
    exact pow_le_pow_left₀ hm.1 hm.2 _
  let g := Q.indicator (fun x => L x^n * A (x 0))
  have hg : Integrable g := (integrable_indicator_iff h.body.compact.measurableSet).mpr
    (hi.mul_continuousOn (hA.comp (continuous_apply 0)).continuousOn h.body.compact)
  have hge := (he.integrable_comp_emb e.measurableEmbedding).mpr hg
  have hid (w : ℝ) : (∫ x : Plane, g (e (w,x))) = fiber Q L n w * A w := by
    rw [fiber_indicator h.body, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    simp [g, heq, indicator]
  constructor
  · simp_rw [← hid]
    exact hge.integral_prod_left
  rw [← integral_indicator h.body.compact.measurableSet, ← he.integral_comp' g,
    integral_prod (fun p => g (e p)) hge]
  simp_rw [hid]

theorem Weight.density_int (h : Weight Q L M) (n : ℕ) : IntegrableOn (density Q L n) unitI := by
  have hi := (h.fiber_fubini n (continuous_const (y := (1:ℝ)))).1
  simp only [mul_one] at hi
  exact (hi.const_mul _).integrableOn

def Peak (Q : Set Space) (t : ℝ) := IsGreatest ((fun x : Space => x 0) '' Q) t

theorem Peak.bound {t : ℝ} (ht : Peak Q t) (h : Body Q) {x : Space} (hx : x ∈ Q) :
    x 0 ∈ Icc (-t) t :=
  ⟨neg_le.mp (show -x 0 ≤ t from ht.2 ⟨-x,(h.symm _).mp hx,rfl⟩), ht.2 ⟨x,hx,rfl⟩⟩

theorem Peak.vanish {t w : ℝ} (ht : Peak Q t) (h : Body Q) (hw : w ∉ Icc (-t) t)
    (L : Space → ℝ) (n : ℕ) : fiber Q L n w = 0 := by
  have he : slice Q w = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    hw (ht.bound h (x := pt w x) hx)
  simp [fiber, he]

theorem Weight.project (h : Weight Q L M) {t : ℝ} (ht : Peak Q t) (ht1 : t ≤ 1)
    (n : ℕ) {A : ℝ → ℝ} (hA : Continuous A) (he : ∀ w, A (-w) = A w) :
    avg Q (fun x => L x^n * A (x 0)) = moment (density Q L n) A := by
  obtain ⟨hi,hs⟩ := h.fiber_fubini n hA
  let g := fun w => fiber Q L n w * A w
  have hout (w : ℝ) (hw : w ∉ Icc (-1) 1) : g w = 0 := by
    have hw' : w ∉ Icc (-t) t := fun h' => hw ⟨(neg_le_neg ht1).trans h'.1,h'.2.trans ht1⟩
    simp [g, ht.vanish h.body hw']
  have heq : (∫ x in (0:ℝ)..1, g x) = ∫ x in (-1:ℝ)..0, g x := by
    simpa only [g, he, h.fiber_even, neg_zero] using
      intervalIntegral.integral_comp_neg g (a := 0) (b := 1)
  have hd : (∫ w, g w) = 2 * ∫ w in unitI, g w := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout, unitI,
      integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (a := -1) (b := 0))
        (hi.intervalIntegrable (a := 0) (b := 1)), ← heq, two_mul]
  rw [avg, hs, hd, moment]
  simp only [density, mul_assoc, integral_const_mul, g]
  ring

end Axis
end Segments
