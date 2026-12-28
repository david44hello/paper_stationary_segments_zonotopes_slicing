-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.RadialIntegral

@[expose] public section
noncomputable section
namespace Segments
namespace PlanarLoss

set_option autoImplicit false
open MeasureTheory Set

/-! Translate the polar comparison to a boundary point and use the positive
half of a symmetric base. Ratios of ray lengths never enter the comparison. -/

variable {S : Set Plane} {f g : Plane → ℝ} {p : Plane}

private theorem rescale (f : Plane → ℝ) (p θ : Plane) {r : ℝ} (hr : 0 ≤ r) :
    r^2 / 2 * (∫ y in Icc (0:ℝ) 1, 2*y * f (p + y • (r • θ))) =
      ∫ t in Icc (0:ℝ) r, t * f (p + t • θ) := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hr]
  have he := intervalIntegral.smul_integral_comp_mul_right
    (a := 0) (b := 1) (fun t => t * f (p + t • θ)) r
  simp only [zero_mul, one_mul, smul_eq_mul] at he
  rw [← he, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [smul_smul]
  ring

/-- Compare normalized rays in a planar convex set based at any of its points.
The zero-length rays contribute zero by the same rescaling identity. -/
theorem compare_from (hc : IsCompact S) (hv : Convex ℝ S) (hp : p ∈ S)
    (hf : IntegrableOn f S) (hg : IntegrableOn g S)
    (hray : ∀ w : Plane, (∀ y ∈ Icc (0:ℝ) 1, p + y • w ∈ S) →
      (∫ y in Icc (0:ℝ) 1, 2*y * f (p+y • w)) ≤
        ∫ y in Icc (0:ℝ) 1, 2*y * g (p+y • w)) :
    (∫ x in S, f x) ≤ ∫ x in S, g x := by
  have ha := measurePreserving_add_left volume p
  have he : MeasurableEmbedding (fun x : Plane => p + x) :=
    (Homeomorph.addLeft p).measurableEmbedding
  have ht : IsCompact ((fun x => p+x) ⁻¹' S) :=
    (Homeomorph.addLeft p).isClosedEmbedding.isCompact_preimage hc
  rw [← ha.setIntegral_preimage_emb he f S, ← ha.setIntegral_preimage_emb he g S]
  refine Radial.setIntegral_le_of_ray ht (hv.translate_preimage_right p) (by simpa using hp)
    ((ha.integrableOn_comp_preimage he).mpr hf) ((ha.integrableOn_comp_preimage he).mpr hg) ?_
  intro θ _ r hr hin
  have h := hray (r • θ) (by
    intro y hy
    rw [smul_smul]
    exact hin (y*r) ⟨mul_nonneg hy.1 hr, mul_le_of_le_one_left hr hy.2⟩)
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ r^2/2 by positivity)
  rw [rescale f p θ hr, rescale g p θ hr] at h'
  simpa only [Plane, Vec, Module.finrank_pi, Fintype.card_fin,
    show 2 - 1 = (1:ℕ) by rfl, pow_one] using h'

def half (S : Set Plane) (l : Plane →ₗ[ℝ] ℝ) := S ∩ {x | 0 ≤ l x}

private theorem double_half (hS : Body S) {l : Plane →ₗ[ℝ] ℝ} (hl : 0 < l p)
    (hf : IntegrableOn f S) (he : ∀ x ∈ S, f (-x) = f x) :
    (∫ x in S, f x) = 2 * ∫ x in half S l, f x := by
  let H := half S l
  let T := Neg.neg ⁻¹' H
  have hu : H ∪ T = S := by
    ext x
    simp only [H, T, half, mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage, map_neg,
      ← hS.symm x, neg_nonneg]
    exact ⟨fun h => h.elim And.left And.left, fun hx =>
      (le_total 0 (l x)).imp (And.intro hx) (And.intro hx)⟩
  have hm : MeasurableSet H := hS.compact.measurableSet.inter
    (isClosed_le continuous_const l.continuous_of_finiteDimensional).measurableSet
  have ht : MeasurableSet T := measurable_neg hm
  have hker : LinearMap.ker l ≠ ⊤ := by
    intro hk
    have hh : p ∈ LinearMap.ker l := hk.symm ▸ Submodule.mem_top
    exact hl.ne' (LinearMap.mem_ker.mp hh)
  have hd : AEDisjoint volume H T := by
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume (LinearMap.ker l) hker)
    intro x hx
    exact LinearMap.mem_ker.mpr (le_antisymm (by simpa using hx.2.2) hx.1.2)
  have hfH := hf.mono_set (show H ⊆ S from inter_subset_left)
  have hfT := hf.mono_set (show T ⊆ S by rw [← hu]; exact subset_union_right)
  have hn : (∫ x in T, f x) = ∫ x in H, f x := by
    have hmneg := Measure.measurePreserving_neg (volume : Measure Plane)
    rw [← hmneg.setIntegral_preimage_emb (Homeomorph.neg Plane).measurableEmbedding f H]
    exact setIntegral_congr_fun ht fun x hx => (he x ((hS.symm x).mpr hx.1)).symm
  calc
    _ = ∫ x in H ∪ T, f x := by rw [hu]
    _ = _ := by rw [setIntegral_union₀ hd ht.nullMeasurableSet hfH hfT, hn, two_mul]

/-- Reflect the comparison from one half of the base. The dividing line
is null since the value of the defining linear functional at p is positive. -/
theorem compare_half (hS : Body S) {l : Plane →ₗ[ℝ] ℝ} (hl : 0 < l p) (hp : p ∈ S)
    (hf : IntegrableOn f S) (hg : IntegrableOn g S)
    (hef : ∀ x ∈ S, f (-x) = f x) (heg : ∀ x ∈ S, g (-x) = g x)
    (hray : ∀ w : Plane, (∀ y ∈ Icc (0:ℝ) 1, p + y • w ∈ S) → 0 ≤ l (p+w) →
      (∫ y in Icc (0:ℝ) 1, 2*y * f (p+y • w)) ≤
        ∫ y in Icc (0:ℝ) 1, 2*y * g (p+y • w)) :
    avg S f ≤ avg S g := by
  have hc : IsCompact (half S l) := hS.compact.inter_right
    (isClosed_le continuous_const l.continuous_of_finiteDimensional)
  have hv : Convex ℝ (half S l) := hS.convex.inter ((convex_Ici (0:ℝ)).linear_preimage l)
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  rw [double_half hS hl hf hef, double_half hS hl hg heg]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine compare_from hc hv ⟨hp,hl.le⟩ (hf.mono_set inter_subset_left)
    (hg.mono_set inter_subset_left) ?_
  intro w hw
  exact hray w (fun y hy => (hw y hy).1) (by simpa using (hw 1 (by norm_num)).2)

end PlanarLoss
end Segments
