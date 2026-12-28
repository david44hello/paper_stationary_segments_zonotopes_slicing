-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Square
public import Segments.ZonotopeCube

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

/-! ## Rigidity of the isotropic position of a parallelogram -/

namespace Square

theorem of_parallelepiped {K : Set Plane} (hc : cov K = 1) (hp : Parallelepiped K) :
    Square K := by
  obtain ⟨A, rfl⟩ := hp
  let M := LinearMap.toMatrix' A.toLinearMap
  rw [Zono.cov_linear A (cube_body 2).compact, Zono.cov_cube] at hc
  have hmat : M.transpose * M = (3:ℝ) • (1 : Mat 2) := by
    change M * ((1/3 : ℝ) • (1 : Mat 2)) * M.transpose = 1 at hc
    rw [Matrix.mul_smul, Matrix.mul_one] at hc
    have hm := mul_eq_one_comm.mp hc
    rw [Matrix.mul_smul] at hm
    rw [← hm, smul_smul]
    norm_num
  let p : Plane := fun i => M i 0
  let q : Plane := fun i => M i 1
  have hp : dotProduct p p = 3 := by
    change (M.transpose * M) 0 0 = _
    simp [hmat]
  have hq : dotProduct q q = 3 := by
    change (M.transpose * M) 1 1 = _
    simp [hmat]
  have hpq : dotProduct p q = 0 := by
    change (M.transpose * M) 0 1 = _
    simp [hmat]
  have hqp := (dotProduct_comm q p).trans hpq
  let r := Real.sqrt 6
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  let u := r⁻¹ • (p+q)
  let v := r⁻¹ • (p-q)
  have huv : Frame u v := by
    unfold Frame UnitDir normSq
    simp only [u, v, smul_dotProduct, dotProduct_smul, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, smul_eq_mul, hp, hq, hpq, hqp]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> nlinarith
  refine ⟨u, v, r, huv, hr, ?_⟩
  rw [diamond_image huv hr]
  have heq : A = diagonalMap huv hr := by
    ext x i
    have hval : A x i = M i 0 * x 0 + M i 1 * x 1 := by
      have he : M.mulVec x = A x := LinearMap.toMatrix'_mulVec _ _
      rw [← he]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hval]
    change p i * x 0 + q i * x 1 = ((r/2*(x 0+x 1)) • u + (r/2*(x 0-x 1)) • v) i
    simp only [u, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [heq]

/-- A nondegenerate isotropic square realizes the mixed-moment constant. -/
theorem attainable : ∃ K : Set Plane, Body K ∧ cov K = 1 ∧ Square K ∧
    ∀ u : Plane, UnitDir u → mixed K u = 14/5 := by
  let s := Real.sqrt 3
  have hs : 0 < s := by unfold s; positivity
  let A : Plane ≃ₗ[ℝ] Plane := {
    toFun := fun x => s • x
    invFun := fun x => s⁻¹ • x
    left_inv := fun x => inv_smul_smul₀ hs.ne' x
    right_inv := fun x => smul_inv_smul₀ hs.ne' x
    map_add' := fun _ _ => smul_add _ _ _
    map_smul' := fun c x => smul_comm s c x }
  have hK := (cube_body 2).linear_image A
  have hc : cov (A '' cube 2) = 1 := by
    rw [Zono.cov_linear A (cube_body 2).compact, Zono.cov_cube]
    have hMat : LinearMap.toMatrix' A.toLinearMap = s • (1 : Mat 2) := by
      have heq : A.toLinearMap = s • LinearMap.id := by rfl
      rw [heq, map_smul, LinearMap.toMatrix'_id]
    rw [hMat, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul,
      show s * s * (1/3 : ℝ) = 1 by nlinarith [show s^2 = 3 from Real.sq_sqrt (by norm_num)]]
    exact one_smul ℝ _
  have hsq := of_parallelepiped hc ⟨A, rfl⟩
  exact ⟨_, hK, hc, hsq, fun _ hu => mixed_eq hK hc hsq hu⟩

end Square

end Segments
