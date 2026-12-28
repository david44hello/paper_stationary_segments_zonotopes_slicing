-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.PrismCovariance
public import Segments.ZonotopePrism

@[expose] public section
noncomputable section
namespace Segments

set_option autoImplicit false
open Set MeasureTheory

/-! Normalize the covariance and direct a chosen segment along the first axis. -/

open scoped MatrixOrder

/-- The inverse positive square root of the covariance whitens the body. -/
theorem Body.exists_whitening {n : ℕ} {K : Set (Vec n)} (hK : Body K) :
    ∃ W : Vec n ≃ₗ[ℝ] Vec n, cov (W '' K) = 1 := by
  let S := CFC.sqrt (cov K)
  have hC := hK.cov_posDef
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSS : S * S = cov K := CFC.sqrt_mul_sqrt_self _ hC.posSemidef.nonneg
  have hu : IsUnit S := isUnit_of_mul_isUnit_left (hSS.symm ▸ hC.isUnit : IsUnit (S * S))
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hi : IsUnit S⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hu
  let W := (S⁻¹).toLinearEquiv' hi.invertible
  have hw : LinearMap.toMatrix' W.toLinearMap = S⁻¹ := Matrix.toMatrix'_mulVecLin _
  have ht := (Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian).eq
  refine ⟨W, ?_⟩
  rw [Zono.cov_linear W hK.compact, hw, ht, ← hSS, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hd, Matrix.one_mul, Matrix.mul_nonsing_inv _ hd]

/-- Complete a unit vector to the first row of an orthogonal matrix. -/
theorem orthogonal_vertical {h : ℕ} {u : Vec (h+1)} (hu : normSq u = 1) :
    ∃ R : Mat (h+1), R * R.transpose = 1 ∧ R.mulVec u = Pi.single 0 1 := by
  obtain ⟨B, p⟩ := Zono.projection hu
  let R : Mat (h+1) := Matrix.of (Fin.cons (α := fun _ => Vec (h+1)) u (fun i => B i))
  have hzero : R 0 = u := rfl
  have hsucc (i : Fin h) : R i.succ = B i := by
    funext j
    simp [R]
  have hperp (i : Fin h) : dotProduct (B i) u = 0 := congrFun p.1 i
  have hrows (i j : Fin h) : dotProduct (B i) (B j) = if i = j then 1 else 0 := by
    rw [← Matrix.one_apply]
    exact congrArg (fun M : Mat h => M i j) p.2
  have hR : R * R.transpose = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change dotProduct (R i) (R j) = _
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact hu
    · rename_i i
      rw [dotProduct_comm]
      simp [hzero, hsucc, hperp, (Fin.succ_ne_zero i).symm]
    · simp [hzero, hsucc, hperp]
    · simp [hsucc, hrows]
  have hcol : R.transpose.mulVec (Pi.single 0 1) = u := by
    rw [Matrix.mulVec_single_one]
    exact hzero
  refine ⟨R, hR, ?_⟩
  rw [← hcol, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

/-- Section 2 normalization. Whitening is followed by an orthogonal change of
coordinates so the segment length is rescaled by a strictly positive factor. -/
theorem whiten_vertical {h : ℕ} {K : Set (Vec (h+1))} (hK : Body K)
    {e : Vec (h+1)} (he : normSq e = 1) :
    ∃ (A : Vec (h+1) ≃ₗ[ℝ] Vec (h+1)) (c : ℝ),
      0 < c ∧ A e = c • Pi.single 0 1 ∧ cov (A '' K) = 1 := by
  obtain ⟨W, hw⟩ := hK.exists_whitening
  have he' : e ≠ 0 := by
    intro h0
    simp [normSq, h0] at he
  have hwne : W e ≠ 0 := fun h0 => he' (W.injective (h0.trans W.map_zero.symm))
  obtain ⟨c, u, hc, hu, hWu⟩ := Zono.unit hwne
  obtain ⟨R, hR, hRu⟩ := orthogonal_vertical hu
  have hr := (Matrix.isUnit_iff_isUnit_det R).mpr (Matrix.isUnit_det_of_right_inverse hR)
  let T := R.toLinearEquiv' hr.invertible
  have ht : LinearMap.toMatrix' T.toLinearMap = R := Matrix.toMatrix'_mulVecLin _
  refine ⟨W.trans T, c, hc, ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, hWu, map_smul, show T u = Pi.single 0 1 from hRu]
  · have him : W.trans T '' K = T '' (W '' K) := (Set.image_image T W K).symm
    rw [him, Zono.cov_linear T (hK.linear_image W).compact,
      ht, hw, Matrix.mul_one, hR]

end Segments
