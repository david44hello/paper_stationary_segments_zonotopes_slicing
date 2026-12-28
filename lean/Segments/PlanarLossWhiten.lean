-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PlanarLossFit

@[expose] public section
noncomputable section
namespace Segments
namespace PlanarLoss

set_option autoImplicit false
open MeasureTheory Set

open Chord Chord.Forward

variable {Q : Set Plane} {R : Plane → ℝ} {j₀ g₀ : ℝ}

/-- Transport all four width properties, including concavity at boundary points. -/
theorem Width.linear_image (hQ : Body Q) (hR : Width Q R) (W : Plane ≃ₗ[ℝ] Plane) :
    Width (W '' Q) (fun x => R (W.symm x)) where
  measurable := hR.measurable.comp W.symm.continuous_of_finiteDimensional.measurable
  concave := by
    refine ⟨(hQ.linear_image W).convex, ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    simp only [map_add, map_smul, LinearEquiv.symm_apply_apply]
    exact hR.concave.2 hx hy ha hb hab
  even := by
    rintro _ ⟨x,hx,rfl⟩
    simp only [map_neg, LinearEquiv.symm_apply_apply, hR.even x hx]
  lower := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [LinearEquiv.symm_apply_apply] using hR.lower x hx

private theorem weighted_quad (hQ : Body Q) (hR : Width Q R)
    (hmom : ∀ i j : Fin 2, avg Q (fun x => R x * (x i * x j)) =
      if i = j then (1:ℝ) else 0) (N : Mat 2) :
    avg Q (fun x => R x * quad N x) = N.trace := by
  have hsum (f : Fin 2 → Plane → ℝ) (hf : ∀ i, Continuous (f i)) :
      avg Q (fun x => R x * ∑ i, f i x) = ∑ i, avg Q (fun x => R x * f i x) := by
    simp only [Finset.mul_sum, avg]
    rw [integral_finsetSum, Finset.sum_div]
    intro i _
    exact hR.integrable hQ (fun x r => r * f i x) (by fun_prop)
  have he (x : Plane) : quad N x = ∑ i, ∑ j, N i j * (x i * x j) := by
    simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm (x _)]
  have hentry (i j : Fin 2) :
      avg Q (fun x => R x * (N i j * (x i * x j))) =
        N i j * (if i = j then (1:ℝ) else 0) := by
    simp_rw [mul_left_comm (R _) (N i j)]
    rw [avg_mul, hmom]
  rw [funext he, hsum (fun i x => ∑ j, N i j * (x i * x j)) (by intros; fun_prop)]
  change _ = ∑ i, N i i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsum (fun j x => N i j * (x i * x j)) (by intros; fun_prop)]
  simp [hentry]

/-- The quadratic pairing on an arbitrary whitened image.
The defect matrix in the new coordinates is I − A Aᵀ. -/
theorem pairing_image (hQ : Body Q) (hR : Width Q R)
    (hmom : ∀ i j : Fin 2, avg Q (fun x => R x * (x i * x j)) =
      if i = j then (1:ℝ) else 0) (W : Plane ≃ₗ[ℝ] Plane) (N : Mat 2) :
    let A := LinearMap.toMatrix' W.toLinearMap
    avg (W '' Q) (fun x => R (W.symm x) * quad N x) =
      N.trace - (N * (1-A*A.transpose)).trace := by
  let A := LinearMap.toMatrix' W.toLinearMap
  have he (x : Plane) : quad N (W x) = quad (A.transpose * (N * A)) x := by
    have hA : W x = A.mulVec x := by
      dsimp [A]
      rw [LinearMap.toMatrix'_mulVec]
      rfl
    rw [hA, quad, quad, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x,
      Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  dsimp only
  rw [avg_image]
  simp only [LinearEquiv.symm_apply_apply, he]
  rw [weighted_quad hQ hR hmom, Matrix.trace_mul_comm, Matrix.mul_assoc, mul_sub,
    mul_one, Matrix.trace_sub, sub_sub_cancel]

/-- The traces entering both the energy and the spectral gap are
independent of the whitening. -/
private theorem invariants {A C : Mat 2} (hw : A * C * A.transpose = 1) :
    (1-A*A.transpose).trace = (1-C⁻¹).trace ∧
    energy (1-A*A.transpose) = energy (1-C⁻¹) := by
  have hinv : C⁻¹ = A.transpose * A := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.mp hw
  have hsq : (A * A.transpose * (A * A.transpose)).trace =
      (A.transpose * A * (A.transpose * A)).trace := by
    simpa only [sq] using Matrix.trace_mul_pow_comm A A.transpose 2
  rw [hinv]
  simp only [energy, mul_sub, sub_mul, one_mul, mul_one, Matrix.trace_sub, hsq,
    Matrix.trace_mul_comm A A.transpose, and_self]

/-- Equation (threegain) on the original base. The identity weighted
second moment is the horizontal block of the isotropic band covariance. -/
theorem planar_gain (hQ : Body Q) (hR : Width Q R) (hr : avg Q R = 1)
    (hmom : ∀ i j : Fin 2, avg Q (fun x => R x * (x i * x j)) =
      if i = j then (1:ℝ) else 0)
    (hz : avg Q (fun x => (R x-1)^2) ≤ 7/80)
    (hj₀ : 1/5 ≤ j₀) (hjj : j₀ ≤ (1-(cov Q)⁻¹).trace) (hj : (1-(cov Q)⁻¹).trace ≤ 8/25)
    (hg₀ : 1/4 ≤ g₀) (hgg : g₀^2 ≤ 2*energy (1-(cov Q)⁻¹) - 5/2*(1-(cov Q)⁻¹).trace^2) :
    gain j₀ g₀ ≤ 2*avg Q (fun x => (R x-1)^2) - energy (1-(cov Q)⁻¹) := by
  obtain ⟨W,hi⟩ := hQ.exists_whitening
  have hw := hi
  rw [Zono.cov_linear W hQ.compact] at hw
  obtain ⟨ht,he⟩ := invariants hw
  have hbd : ∃ C : ℝ, ∀ x ∈ Q, |R x| ≤ C := by
    refine ⟨R 0, fun x hx => ?_⟩
    rw [abs_of_nonneg (by linarith only [hR.lower x hx] : 0 ≤ R x)]
    exact (hR.range hQ x hx).2
  have hF : energy (1-(cov Q)⁻¹) ≤ 2*avg Q (fun x => (R x-1)^2) :=
    Reverse.planar_trace_bound hQ theorem_1_3 hR.measurable hbd hr hmom
  rw [← he] at hF hgg ⊢
  rw [← ht] at hjj hj hgg
  apply normalized_gain_of_bound (hQ.linear_image W) hi (hR.linear_image hQ W) _ _
    (Matrix.isSymm_one.sub (Matrix.isSymm_mul_transpose_self _))
    (pairing_image hQ hR hmom W _) hF hz hj₀ hjj hj hg₀ hgg
  · simpa only [avg_image, LinearEquiv.symm_apply_apply] using hr
  · rw [avg_image]
    simp only [LinearEquiv.symm_apply_apply]

theorem chord_width {m r : Plane → ℝ} {b : ℝ} (hd : Chord.Data Q m r b) (hb : 0 < b)
    (hl : ∀ x ∈ Q, 1-2/3 ≤ Chord.Stats.R Q r x) : Width Q (Chord.Stats.R Q r) where
  measurable := hd.measurable_r.div_const _
  concave := by
    refine ((Geometry.radius_concave hd).smul (inv_nonneg.mpr (avg_r_pos hb hd).le)).congr ?_
    intro x _
    simp only [smul_eq_mul, Chord.Stats.R, div_eq_mul_inv, mul_comm]
  even := fun x hx => by rw [Chord.Stats.R, Chord.Stats.R, hd.even x hx]
  lower := fun x hx => by linarith only [hl x hx]

/-- Chord-data version, using the paper's z and the covariance of the
original planar base. -/
theorem chord_gain {m r : Plane → ℝ} {b : ℝ} (hd : Chord.Data Q m r b) (hb : 0 < b)
    (hK : Body (band Q m r)) (hi : cov (band Q m r) = 1)
    (hl : ∀ x ∈ Q, 1-2/3 ≤ Chord.Stats.R Q r x) (hz : Chord.Stats.z Q r ≤ 7/80)
    (hj₀ : 1/5 ≤ j₀) (hjj : j₀ ≤ (1-(cov Q)⁻¹).trace) (hj : (1-(cov Q)⁻¹).trace ≤ 8/25)
    (hg₀ : 1/4 ≤ g₀) (hgg : g₀^2 ≤ 2*energy (1-(cov Q)⁻¹) - 5/2*(1-(cov Q)⁻¹).trace^2) :
    gain j₀ g₀ ≤ 2*Chord.Stats.z Q r - energy (1-(cov Q)⁻¹) :=
  planar_gain hd.body (chord_width hd hb hl) (Chord.Stats.mean hb hd)
    (Chord.Stats.horizontal hd hb hK hi) hz hj₀ hjj hj hg₀ hgg

end PlanarLoss
end Segments
