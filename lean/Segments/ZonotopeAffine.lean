-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs
public import Segments.ZonotopeBasic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
namespace Segments

namespace Zono
variable {n : ℕ} {K : Set (Vec n)}

theorem integral_linear (A : Vec n ≃ₗ[ℝ] Vec n) (hK : IsCompact K) (f : Vec n → ℝ) :
    (∫ x in A '' K, f x) = |LinearMap.det A.toLinearMap| * ∫ x in K, f (A x) := by
  let L := A.toLinearMap.toContinuousLinearMap
  have hd (x : Vec n) (_ : x ∈ K) : HasFDerivWithinAt A L K x :=
    L.hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
    (f' := fun _ => L) hd A.injective.injOn f]
  simp only [smul_eq_mul, integral_const_mul]
  rfl

theorem volume_linear (A : Vec n ≃ₗ[ℝ] Vec n) (hK : IsCompact K) :
    volume.real (A '' K) = |LinearMap.det A.toLinearMap| * volume.real K := by
  simpa using integral_linear A hK (fun _ => 1)

theorem avg_linear (A : Vec n ≃ₗ[ℝ] Vec n) (hK : IsCompact K) (f : Vec n → ℝ) :
    avg (A '' K) f = avg K (fun x => f (A x)) := by
  rw [avg, avg, integral_linear A hK, volume_linear A hK]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr A.isUnit_det'.ne_zero)

theorem avg_sum (hK : IsCompact K) (a : Vec n) (f : Fin n → Vec n → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    avg K (fun x => ∑ k, a k * f k x) = ∑ k, a k * avg K (f k) := by
  simp only [avg]
  rw [integral_finsetSum, Finset.sum_div]
  · simp_rw [integral_const_mul, mul_div_assoc]
  · exact fun i _ => ((continuous_const (y := a i)).mul (hf i)).continuousOn.integrableOn_compact hK

theorem cov_linear (A : Vec n ≃ₗ[ℝ] Vec n) (hK : IsCompact K) :
    cov (A '' K) = (LinearMap.toMatrix' A.toLinearMap) * cov K *
      (LinearMap.toMatrix' A.toLinearMap).transpose := by
  let M := LinearMap.toMatrix' A.toLinearMap
  have hA (x : Vec n) (i : Fin n) : A x i = ∑ k, M i k * x k := by
    change A x i = M.mulVec x i
    dsimp [M]
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  ext i j
  rw [cov, Matrix.of_apply, avg_linear A hK]
  simp_rw [hA _ i, Finset.sum_mul, mul_assoc]
  rw [avg_sum hK (M i) (fun k x => x k * A x j) (fun k =>
    (continuous_apply k).mul ((continuous_apply j).comp A.continuous_of_finiteDimensional))]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp_rw [hA _ j, Finset.mul_sum,
    show ∀ (x : Vec n) (l : Fin n), x k * (M j l * x l) = M j l * (x k * x l) from
      fun _ _ => mul_left_comm _ _ _]
  rw [avg_sum hK (M j) (fun l x => x k * x l)
    (fun l => (continuous_apply k).mul (continuous_apply l)), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem iso_linear (A : Vec n ≃ₗ[ℝ] Vec n) (hK : IsCompact K) :
    iso (A '' K) = iso K := by
  rw [iso, iso, cov_linear A hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix', volume_linear A hK, mul_pow, sq_abs]
  have hd : LinearMap.det A.toLinearMap ≠ 0 := A.isUnit_det'.ne_zero
  rw [show 12 ^ n * (LinearMap.det A.toLinearMap * (cov K).det * LinearMap.det A.toLinearMap) =
    LinearMap.det A.toLinearMap ^ 2 * (12 ^ n * (cov K).det) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hd)

end Zono

end Segments
