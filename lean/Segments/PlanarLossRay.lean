-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PlanarLossRadius
public import Segments.PlanarLossPolar
public import Segments.ForwardWeighted

@[expose] public section
noncomputable section
namespace Segments
namespace PlanarLoss

set_option autoImplicit false
open MeasureTheory Set

open Chord.Forward

variable {S : Set Plane} {R : Plane → ℝ} {N : Mat 2} {p : Plane}

/-- Geometric properties of the normalized width on a planar base.
No continuity at the boundary is imposed. -/
structure Width (S : Set Plane) (R : Plane → ℝ) : Prop where
  measurable : Measurable R
  concave : ConcaveOn ℝ S R
  even : ∀ x ∈ S, R (-x) = R x
  lower : ∀ x ∈ S, 1/3 ≤ R x

theorem Width.range (hR : Width S R) (hS : Body S) (x : Plane) (hx : x ∈ S) :
    R x ∈ Icc (1/3) (R 0) := by
  have h := hR.concave.2 hx ((hS.symm x).mp hx) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← smul_add, ← smul_add, add_neg_cancel, smul_zero, hR.even x hx, smul_eq_mul] at h
  exact ⟨hR.lower x hx, by linarith only [h]⟩

private theorem integrable_compact_range {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {T : Set E} (hc : IsCompact T) {r : E → ℝ} (hm : Measurable r) {a b : ℝ}
    (hb : ∀ x ∈ T, r x ∈ Icc a b) (F : E → ℝ → ℝ)
    (hF : Continuous (fun z : E × ℝ => F z.1 z.2)) :
    IntegrableOn (fun x => F x (r x)) T := by
  obtain ⟨C,hC⟩ := (hc.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    hF.continuousOn
  refine IntegrableOn.of_bound hc.measure_lt_top
    (hF.measurable.comp (measurable_id.prodMk hm)).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  exact hC (x,r x) ⟨hx,hb x hx⟩

theorem Width.integrable (hR : Width S R) (hS : Body S) (F : Plane → ℝ → ℝ)
    (hF : Continuous (fun z : Plane × ℝ => F z.1 z.2)) :
    IntegrableOn (fun x => F x (R x)) S :=
  integrable_compact_range hS.compact hR.measurable (hR.range hS) F hF

private theorem Width.ray_concave (hR : Width S R) {w : Plane}
    (hw : ∀ y ∈ Icc (0:ℝ) 1, p + y • w ∈ S) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fun y => R (p + y • w) - 1/3) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hR.concave.2 (hw x hx) (hw y hy) ha hb hab
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul,
    smul_smul, smul_smul, ← add_smul] at h
  simp only [smul_eq_mul] at h ⊢
  linarith only [h, hab]

theorem continuous_quad (N : Mat 2) : Continuous (quad N) := by
  unfold quad Matrix.mulVec dotProduct
  fun_prop

/-- The linear term of the quadratic form at p. -/
def linearTerm (N : Mat 2) (p : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun x := dotProduct p (N.mulVec x) + dotProduct x (N.mulVec p)
  map_add' x y := by rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring
  map_smul' c x := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, RingHom.id_apply, smul_add]

private theorem linear_self (N : Mat 2) (p : Plane) : linearTerm N p p = 2 * quad N p := by
  change quad N p + quad N p = _
  rw [two_mul]

private theorem quad_ray (N : Mat 2) (p w : Plane) (y : ℝ) :
    quad N (p + y • w) = quad N p + linearTerm N p w * y + quad N w * y^2 := by
  change _ = quad N p + (dotProduct p (N.mulVec w) + dotProduct w (N.mulVec p)) * y + _
  simp only [quad, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem quad_even (N : Mat 2) (x : Plane) : quad N (-x) = quad N x := by
  rw [quad, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, quad]

def errorSq (N : Mat 2) (m : ℝ) (R : Plane → ℝ) (x : Plane) :=
  (2/3 + m - quad N x - (R x-1/3))^2

theorem Width.error_integrable (hR : Width S R) (hS : Body S) (N : Mat 2) (m : ℝ) :
    IntegrableOn (errorSq N m R) S := by
  have hc := continuous_quad N
  exact hR.integrable hS (fun x r => (2/3 + m - quad N x - (r-1/3))^2) (by fun_prop)

/-- Integrate the loss on all rays from p in the positive half-plane,
then use symmetry. The comparison function has mean κ² L⁶/75. -/
theorem radial_loss (hS : Body S) (hR : Width S R) (hp : p ∈ S)
    (hM : 0 < quad N p) {m κ L : ℝ} (hmean : avg S (quad N) = m)
    (hk : 0 ≤ κ) (hL : 0 < L) (h1 : L ≤ 1)
    (hA : 2/3+m-quad N p ≤ -3 * κ * L^2 / 5) (hm : 2*m+2*quad N p/3 ≤ κ) :
    κ^2 * L^6 / 75 ≤ avg S (errorSq N m R) := by
  let F (x : Plane) := κ * L^6 / 75 * (κ + 2*m - 2*quad N x)
  have hc := continuous_quad N
  have hF : Continuous F := by unfold F; fun_prop
  have hμ : avg S F = κ^2 * L^6 / 75 := by
    have hq : IntegrableOn (fun x => 2*quad N x) S :=
      ContinuousOn.integrableOn_compact hS.compact (by fun_prop)
    unfold F
    rw [avg_mul, avg_sub (integrableOn_const hS.compact.measure_lt_top.ne) hq,
      avg_mul, avg_const hS, hmean]
    ring
  rw [← hμ]
  have hl : 0 < linearTerm N p p := by rw [linear_self]; positivity
  refine compare_half hS hl hp (hF.continuousOn.integrableOn_compact hS.compact)
    (hR.error_integrable hS N m) (fun x _ => by simp only [F, quad_even])
    (fun x hx => by simp only [errorSq, quad_even, hR.even x hx]) ?_
  intro w hw hB
  rw [map_add, linear_self] at hB
  have hz : 0 ≤ R (p + (0:ℝ) • w) - 1/3 := sub_nonneg.mpr (hR.lower _ (hw 0 (by norm_num)))
  simp only [F, errorSq, quad_ray]
  refine radius_compare (hR.ray_concave hw) hz hk hL h1 hA hm hB (quad N w) ?_
  exact integrable_compact_range isCompact_Icc
    (hR.measurable.comp (show Measurable (fun y : ℝ => p+y • w) by fun_prop))
    (fun y hy => hR.range hS _ (hw y hy))
    (fun y r => 2*y * (2/3+m-(quad N p+linearTerm N p w*y+quad N w*y^2)-(r-1/3))^2)
    (by fun_prop)

end PlanarLoss
end Segments
