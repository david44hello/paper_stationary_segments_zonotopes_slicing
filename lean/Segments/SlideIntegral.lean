-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ZonotopeAffine
public import Segments.PlaneSlide

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set MeasureTheory Filter Topology
namespace Segments
namespace Slide


/-- Horizontal coordinate fixed, vertical coordinate translated on each chord. -/
def shear (β : ℝ → ℝ) (t : ℝ) (x : Plane) : Plane :=
  ![x 0, t * β (x 0) + x 1]

theorem shear_cont {β : ℝ → ℝ} (hβ : Continuous β) (t : ℝ) :
    Continuous (shear β t) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [shear] <;> fun_prop

theorem shear_cancel (β : ℝ → ℝ) (t : ℝ) (x : Plane) :
    shear β (-t) (shear β t x) = x := by
  ext i
  fin_cases i <;> simp [shear]

def shearEquiv {β : ℝ → ℝ} (hβ : Continuous β) (t : ℝ) : Plane ≃ₜ Plane where
  toFun := shear β t
  invFun := shear β (-t)
  left_inv := shear_cancel β t
  right_inv x := by simpa using shear_cancel β (-t) x
  continuous_toFun := shear_cont hβ t
  continuous_invFun := shear_cont hβ (-t)

theorem shear_preserving {β : ℝ → ℝ} (hβ : Continuous β) (t : ℝ) :
    MeasurePreserving (shear β t) volume volume := by
  let T := fun z : ℝ × ℝ => (z.1, t * β z.1 + z.2)
  have hT : MeasurePreserving T volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).skew_product
      (show Measurable (fun z : ℝ × ℝ => t * β z.1 + z.2) by fun_prop)
      (Eventually.of_forall fun x => map_add_left_eq_self volume (t * β x))
  have he := volume_preserving_finTwoArrow ℝ
  have h := (he.symm MeasurableEquiv.finTwoArrow).comp (hT.comp he)
  have eq : shear β t = MeasurableEquiv.finTwoArrow.symm ∘ T ∘ MeasurableEquiv.finTwoArrow := by
    ext x i
    fin_cases i <;> rfl
  rw [eq]
  exact h

theorem shear_integral {β : ℝ → ℝ} (hβ : Continuous β) (t : ℝ) (K : Set Plane)
    (f : Plane → ℝ) :
    (∫ x in shear β t '' K, f x) = ∫ x in K, f (shear β t x) := by
  have he : MeasurableEmbedding (shear β t) :=
    (shearEquiv hβ t).toMeasurableEquiv.measurableEmbedding
  have h := (shear_preserving hβ t).setIntegral_preimage_emb he f (shear β t '' K)
  rw [he.injective.preimage_image] at h
  exact h.symm

theorem shear_volume {β : ℝ → ℝ} (hβ : Continuous β) (t : ℝ) (K : Set Plane) :
    volume.real (shear β t '' K) = volume.real K := by
  simpa using shear_integral hβ t K (fun _ => 1)

theorem shear_avg {β : ℝ → ℝ} (hβ : Continuous β) (t : ℝ) (K : Set Plane)
    (f : Plane → ℝ) :
    avg (shear β t '' K) f = avg K (fun x => f (shear β t x)) := by
  rw [avg, avg, shear_integral hβ, shear_volume hβ]



variable {K : Set Plane}

private theorem avg_sq_pos (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) {f : Plane → ℝ} (hf : Continuous f)
    {p : Plane} (hp : p ∈ K) (hne : f p ≠ 0) :
    0 < avg K (fun x => f x ^ 2) := by
  have hvol : 0 < volume.real K :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hi).ne'
      hc.measure_lt_top.ne
  refine div_pos ?_ hvol
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (f x))
    ((hf.pow 2).continuousOn.integrableOn_compact hc), Measure.restrict_apply' hc.measurableSet]
  have ho : IsOpen (Function.support (fun x => f x ^ 2)) :=
    isOpen_ne_fun (hf.pow 2) continuous_const
  have hcl : p ∈ closure (interior K) := by
    rw [hv.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hp
  have hn := mem_closure_iff.mp hcl _ ho (pow_ne_zero 2 hne)
  exact lt_of_lt_of_le ((ho.inter isOpen_interior).measure_pos volume hn)
    (measure_mono (inter_subset_inter_right _ interior_subset))

private theorem avg_mul_add (hc : IsCompact K) {x f g : Plane → ℝ}
    (hx : Continuous x) (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    avg K (fun z => x z * (t * g z + f z)) =
      avg K (fun z => x z * f z) + t * avg K (fun z => x z * g z) := by
  have eq (z : Plane) : x z * (t * g z + f z) = t * (x z * g z) + x z * f z := by ring
  simp only [avg, eq]
  rw [integral_add, integral_const_mul]
  · ring
  · exact (continuous_const.mul (hx.mul hg)).continuousOn.integrableOn_compact hc
  · exact (hx.mul hf).continuousOn.integrableOn_compact hc

private theorem avg_sq_add (hc : IsCompact K) {f g : Plane → ℝ}
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    avg K (fun z => (t * g z + f z)^2) = avg K (fun z => f z ^ 2)
      + 2*t * avg K (fun z => f z * g z) + t^2 * avg K (fun z => g z ^ 2) := by
  have eq (z : Plane) : (t * g z + f z)^2 =
      t^2 * g z ^ 2 + (2*t * (f z * g z) + f z ^ 2) := by ring
  simp only [avg, eq]
  have h₁ : Continuous (fun z => t^2 * g z ^ 2) := by fun_prop
  have h₂ : Continuous (fun z => 2*t * (f z * g z)) := by fun_prop
  have h₃ : Continuous (fun z => f z ^ 2) := hf.pow 2
  rw [integral_add, integral_add (h₂.continuousOn.integrableOn_compact hc)
      (h₃.continuousOn.integrableOn_compact hc),
    integral_const_mul, integral_const_mul]
  · ring
  · exact h₁.continuousOn.integrableOn_compact hc
  · exact (h₂.add h₃).continuousOn.integrableOn_compact hc

private theorem strict_cs (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) {x g : Plane → ℝ} (hx : Continuous x) (hg : Continuous g)
    {p q : Plane} (hp : p ∈ K) (hq : q ∈ K) (hxp : x p ≠ 0) (hgp : g p = 0)
    (hgq : g q ≠ 0) :
    (avg K (fun z => x z * g z))^2 <
      avg K (fun z => x z ^ 2) * avg K (fun z => g z ^ 2) := by
  let a := avg K (fun z => x z ^ 2)
  let d := avg K (fun z => x z * g z)
  have ha : 0 < a := avg_sq_pos hc hv hi hx hp hxp
  let t := -d / a
  have hpos : 0 < avg K (fun z => (t * x z + g z)^2) := by
    have hf : Continuous (fun z => t * x z + g z) := by fun_prop
    by_cases ht : t = 0
    · exact avg_sq_pos hc hv hi hf hq (by simpa [ht] using hgq)
    · exact avg_sq_pos hc hv hi hf hp (by simpa [hgp] using mul_ne_zero ht hxp)
  rw [avg_sq_add hc hg hx, show (fun z => g z * x z) = (fun z => x z * g z)
    from funext fun _ => mul_comm _ _] at hpos
  have eq : a * (avg K (fun z => g z ^ 2) + 2*t*d + t^2*a) =
      a * avg K (fun z => g z ^ 2) - d ^ 2 := by
    dsimp only [t]
    field_simp
    ring
  apply sub_pos.mp
  change 0 < a * avg K (fun z => g z ^ 2) - d^2
  rw [← eq]
  exact mul_pos ha hpos



/-- A nonlinear chord translation strictly improves the determinant in at least
one direction. Two witnesses certify the failure of proportionality. -/
theorem shear_strict (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) {β : ℝ → ℝ} (hβ : Continuous β)
    {p q : Plane} (hp : p ∈ K) (hq : q ∈ K) (hxp : p 0 ≠ 0) (hgp : β (p 0) = 0)
    (hgq : β (q 0) ≠ 0) {t : ℝ} (ht : 0 < t) :
    iso K < iso (shear β t '' K) ∨ iso K < iso (shear β (-t) '' K) := by
  let x := fun z : Plane => z 0
  let y := fun z : Plane => z 1
  let g := fun z : Plane => β (z 0)
  have hx : Continuous x := continuous_apply _
  have hy : Continuous y := continuous_apply _
  have hg : Continuous g := hβ.comp hx
  let a := avg K (fun z => x z ^ 2)
  let b := avg K (fun z => x z * y z)
  let c := avg K (fun z => y z ^ 2)
  let d := avg K (fun z => x z * g z)
  let e := avg K (fun z => y z * g z)
  let f := avg K (fun z => g z ^ 2)
  let D := fun s => a * (c + 2*s*e + s^2*f) - (b+s*d)^2
  have hcs : d^2 < a*f := strict_cs hc hv hi hx hg hp hq hxp hgp hgq
  have hdet (s : ℝ) : (cov (shear β s '' K)).det = D s := by
    simp only [Matrix.det_fin_two, cov, Matrix.of_apply, shear_avg hβ, shear,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change avg K (fun z => x z * x z) *
      avg K (fun z => (s * g z + y z) * (s * g z + y z)) -
      avg K (fun z => x z * (s * g z + y z)) *
      avg K (fun z => (s * g z + y z) * x z) = _
    rw [show (fun z => (s * g z + y z) * x z) = (fun z => x z * (s * g z + y z))
      from funext fun _ => mul_comm _ _, ← sq (avg K (fun z => x z * (s * g z + y z)))]
    simp_rw [← sq]
    rw [avg_mul_add hc hx hy hg, avg_sq_add hc hy hg]
  have hd₀ : (cov K).det = D 0 := by
    have h₀ : shear β 0 = id := by ext z i; fin_cases i <;> simp [shear]
    simpa [h₀] using hdet 0
  have hvol : 0 < volume.real K :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hi).ne'
      hc.measure_lt_top.ne
  have improve (s : ℝ) (hs : D 0 < D s) : iso K < iso (shear β s '' K) := by
    rw [iso, iso, hd₀, hdet, shear_volume hβ]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hs (by norm_num)) (by positivity)
  exact (slide_strict (b := b) (c := c) (e := e) hcs ht).imp (improve t) (improve (-t))

end Slide
end Segments
