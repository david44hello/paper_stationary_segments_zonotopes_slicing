-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisSlices

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

open scoped Pointwise ENNReal

/- As in Segments.Berwald (its coordinate conversion is private). -/
variable {h : ℕ} 

private def berwaldEquiv (h : ℕ) : EuclideanSpace ℝ (Fin h) ≃L[ℝ] Vec h :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin h => ℝ)

private theorem berwald_preserving (h : ℕ) :
    MeasurePreserving (berwaldEquiv h) volume volume :=
  PiLp.volume_preserving_ofLp (Fin h)

private theorem berwald_volume (S : Set (Vec h)) :
    volume.real (berwaldEquiv h ⁻¹' S) = volume.real S := by
  rw [measureReal_def, measureReal_def, (berwald_preserving h).measure_preimage_emb
    (berwaldEquiv h).toHomeomorph.measurableEmbedding]

/-- Brunn–Minkowski in product coordinates, with an upper bound on the sum set. -/
private theorem berwald_bm (hh : 2 ≤ h) {A B S : Set (Vec h)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hc : Convex ℝ B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : volume S ≠ ∞)
    (hsub : a • A + b • B ⊆ S) :
    a * volume.real A ^ ((h : ℝ)⁻¹) + b * volume.real B ^ ((h : ℝ)⁻¹) ≤
      volume.real S ^ ((h : ℝ)⁻¹) := by
  let e := berwaldEquiv h
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin h)) ≠ 0 := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hpre : a • (e ⁻¹' A) + b • (e ⁻¹' B) ⊆ e ⁻¹' S := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mem_preimage, map_add, map_smul, map_smul]
    exact hsub ⟨_, ⟨e x, hx, rfl⟩, _, ⟨e y, hy, rfl⟩, rfl⟩
  have hfin : volume (e ⁻¹' S) ≠ ∞ := by
    rw [(berwald_preserving h).measure_preimage_emb e.toHomeomorph.measurableEmbedding]
    exact hS
  have hconv : Convex ℝ (e ⁻¹' B) := hc.linear_preimage e.toLinearMap
  have hm := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hdim
    (hA.preimage e.surjective) (hB.preimage e.surjective)
    (hconv.nullMeasurableSet volume) ha hb
    (ne_top_of_le_ne_top hfin (measure_mono hpre))
  have hle := hm.trans (Real.rpow_le_rpow measureReal_nonneg
    (measureReal_mono hpre hfin) (by positivity))
  simpa only [finrank_euclideanSpace_fin, e, berwald_volume] using hle


variable {Q : Set Space} {L : Space → ℝ} {M t : ℝ}

theorem Peak.slice_ne (ht : Peak Q t) (hQ : Body Q) {w : ℝ} (hw : w ∈ Icc (-t) t) :
    (slice Q w).Nonempty := by
  have hc := hQ.convex.linear_image (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
  change Convex ℝ ((fun x : Space => x 0) '' Q) at hc
  obtain ⟨x,hx,hxt⟩ := ht.1
  have hneg : -t ∈ (fun x : Space => x 0) '' Q :=
    ⟨-x,(hQ.symm x).mp hx, congrArg Neg.neg hxt⟩
  obtain ⟨y,hy,hyw⟩ := hc.ordConnected.out hneg ht.1 hw
  have he : pt w (y ∘ Fin.succ) = y := by
    change y 0 = w at hyw
    ext i
    cases i using Fin.cases <;> simp [hyw]
  exact ⟨y ∘ Fin.succ, by rwa [slice,mem_preimage,he]⟩

theorem Weight.root (h : Weight Q L M) (ht : Peak Q t) :
    ConcaveOn ℝ (Icc (-t) t) (fun w => Real.sqrt (density Q L 0 w)) := by
  have hc : ConcaveOn ℝ (Icc (-t) t)
      (fun w => volume.real (slice Q w) ^ (((2:ℕ):ℝ)⁻¹)) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    apply berwald_bm (h := 2) le_rfl (ht.slice_ne h.body hx) (ht.slice_ne h.body hy)
      (slice_convex h.body _) ha hb (slice_compact h.body _).measure_lt_top.ne
    rintro _ ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    rw [slice,mem_preimage,pt_add]
    exact h.body.convex (show pt x u ∈ Q from hu) (show pt y v ∈ Q from hv) ha hb hab
  refine (hc.smul (Real.sqrt_nonneg (2 / volume.real Q))).congr ?_
  intro w _
  simp only [smul_eq_mul]
  rw [density, Real.sqrt_mul (by positivity)]
  simp [fiber, Real.sqrt_eq_rpow,one_div]

theorem Weight.density_anti (h : Weight Q L M) (ht : Peak Q 1) :
    AntitoneOn (density Q L 0) unitI := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with h' | h'
  · rw [h']
  have hny : -y ∈ Icc (-1) 1 := ⟨neg_le_neg hy.2, by linarith [hy.1]⟩
  have hpy : y ∈ Icc (-1) 1 := ⟨by linarith [hy.1],hy.2⟩
  have hlt : -y < x := by linarith [hx.1]
  have hh := (h.root ht).slope_anti_adjacent hny hpy hlt h'
  have he : density Q L 0 (-y) = density Q L 0 y := by rw [density,density,h.fiber_even]
  rw [he, div_le_div_iff₀ (sub_pos.mpr h') (sub_pos.mpr hlt)] at hh
  have hle : Real.sqrt (density Q L 0 y) ≤ Real.sqrt (density Q L 0 x) := by
    apply le_of_mul_le_mul_right _ (show 0 < y by linarith [hx.1])
    linarith only [hh]
  exact (Real.sqrt_le_sqrt_iff (h.density_nonneg 0 x)).mp hle

/-- The integral on the contracted slice includes a Jacobian of a². -/
theorem homothety (B : Set Plane) (hB : IsCompact B) (a : ℝ) (ha : 0 < a)
    (z : Plane) (g : Plane → ℝ) :
    (∫ y in (fun x => a • x + z) '' B, g y) = a^2 * ∫ x in B, g (a • x + z) := by
  let D := a • ContinuousLinearMap.id ℝ Plane
  have hd (x : Plane) (_ : x ∈ B) :
      HasFDerivWithinAt (fun y => a • y + z) D B x :=
    (D.hasFDerivAt.add_const z).hasFDerivWithinAt
  have hi : Function.Injective (fun x : Plane => a • x + z) :=
    fun _ _ he => (smul_right_injective Plane ha.ne') (add_right_cancel he)
  have hdet : D.det = a^2 := by
    change LinearMap.det (a • (LinearMap.id : Plane →ₗ[ℝ] Plane)) = _
    simp [LinearMap.det_smul, Plane, Vec]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hB.measurableSet
    (f' := fun _ => D) hd hi.injOn g]
  simp only [smul_eq_mul, integral_const_mul,hdet,abs_of_nonneg (sq_nonneg a)]

theorem Weight.contract (h : Weight Q L M) (ht : Peak Q 1)
    (x a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (n : ℕ) :
    a^(n+2) * fiber Q L n x ≤ fiber Q L n (a*x+(1-a)*1) := by
  let y := a*x+(1-a)*1
  obtain ⟨z,hz⟩ := ht.slice_ne h.body (show (1:ℝ) ∈ Icc (-1) 1 by norm_num)
  change pt 1 z ∈ Q at hz
  have hb := sub_nonneg.mpr ha1
  let T : Plane → Plane := fun u => a • u + (1-a) • z
  have hsub : MapsTo T (slice Q x) (slice Q y) := by
    intro u hu
    unfold T y
    rw [slice,mem_preimage,pt_add]
    exact h.body.convex (show pt x u ∈ Q from hu) hz ha.le hb (by ring)
  have hlo (u : Plane) (hu : u ∈ slice Q x) : a*L (pt x u) ≤ L (pt y (T u)) := by
    unfold y T
    rw [pt_add]
    apply le_trans _ (h.conc.2 (show pt x u ∈ Q from hu) hz ha.le hb (by ring))
    exact le_add_of_nonneg_right (mul_nonneg hb (h.mem _ hz).1)
  have hi : IntegrableOn (fun u => L (pt y (T u))^n) (slice Q x) := by
    have hc : Continuous T := by unfold T; fun_prop
    have hm : Measurable (fun u => L (pt y (T u))^n) :=
      (h.meas.comp ((pt_cont y).comp hc).measurable).pow_const _
    have hs := slice_compact h.body x
    apply IntegrableOn.of_bound hs.measure_lt_top hm.aestronglyMeasurable (M^n)
    filter_upwards [ae_restrict_mem hs.measurableSet] with u hu
    have hu' := h.mem (pt y (T u)) (hsub hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu'.1 _)]
    exact pow_le_pow_left₀ hu'.1 hu'.2 _
  calc
    _ = a^2 * ∫ u in slice Q x, a^n*L (pt x u)^n := by
      rw [integral_const_mul,pow_add,fiber]; ring
    _ ≤ a^2 * ∫ u in slice Q x, L (pt y (T u))^n := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply setIntegral_mono_on ((h.fiber_int n x).const_mul _) hi
        (slice_compact h.body x).measurableSet
      intro u hu
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg ha.le (h.mem _ hu).1) (hlo u hu) _
    _ = ∫ u in T '' slice Q x, L (pt y u)^n :=
      (homothety _ (slice_compact h.body x) a ha ((1-a) • z) (fun u => L (pt y u)^n)).symm
    _ ≤ _ := by
      apply setIntegral_mono_set (h.fiber_int n y) _ (Filter.Eventually.of_forall hsub.image_subset)
      filter_upwards [ae_restrict_mem (slice_compact h.body y).measurableSet] with u hu
      exact pow_nonneg (h.mem _ hu).1 _

theorem Weight.ratio (h : Weight Q L M) (ht : Peak Q 1) (n : ℕ)
    (x : ℝ) (hx : x ∈ unitI) (y : ℝ) (hy : y ∈ unitI) (hxy : x ≤ y) :
    density Q L n x * cone (n+2) y ≤ density Q L n y * cone (n+2) x := by
  rcases hy.2.eq_or_lt with he | hy'
  · subst y
    simp only [cone,sub_self,zero_pow (show n+2 ≠ 0 by omega),mul_zero]
    exact mul_nonneg (h.density_nonneg _ _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  have hx' := sub_pos.mpr (hxy.trans_lt hy')
  let a := (1-y)/(1-x)
  have ha : 0 < a := div_pos (sub_pos.mpr hy') hx'
  have ha1 : a ≤ 1 := (div_le_one hx').mpr (by linarith)
  have hid : a*(1-x) = 1-y := div_mul_cancel₀ _ hx'.ne'
  have hlt := h.contract ht x a ha ha1 n
  rw [show a*x+(1-a)*1 = y by linarith] at hlt
  unfold density cone
  rw [← hid, mul_pow]
  have hc : 0 ≤ 2 / volume.real Q := by positivity
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlt
    (pow_nonneg hx'.le (n+2))) hc]

end Axis
end Segments
