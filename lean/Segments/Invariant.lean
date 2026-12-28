-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.GraphMoment
public import Segments.ZonotopeAffine
public import Segments.Frame

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace GraphMoment

variable {K S : Set Plane} {g : ℝ → ℝ} {u : Plane}

theorem symm_cross (S : Set Plane) : cov S 1 0 = cov S 0 1 := by
  simp only [cov, Matrix.of_apply]
  congr 1
  funext x
  exact mul_comm _ _

theorem det_cov (S : Set Plane) :
    (cov S).det = cov S 0 0 * cov S 1 1 - (cov S 0 1)^2 := by
  rw [Matrix.det_fin_two, symm_cross, sq]

theorem image_cov (hK : Body K) (hcov : cov K = 1) (A : Plane ≃ₗ[ℝ] Plane) :
    cov (A '' K) = LinearMap.toMatrix' A.toLinearMap *
      (LinearMap.toMatrix' A.toLinearMap).transpose := by
  rw [Zono.cov_linear A hK.compact, hcov, Matrix.mul_one]

theorem det_image_pos (hK : Body K) (hcov : cov K = 1) (A : Plane ≃ₗ[ℝ] Plane) :
    0 < (cov (A '' K)).det := by
  rw [image_cov hK hcov, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix']
  exact mul_self_pos.mpr A.isUnit_det'.ne_zero

theorem mahalanobis (hK : Body K) (hcov : cov K = 1) (A : Plane ≃ₗ[ℝ] Plane)
    (x : Plane) :
    cov (A '' K) 1 1 * A x 0 ^ 2 - 2 * cov (A '' K) 0 1 * A x 0 * A x 1 +
      cov (A '' K) 0 0 * A x 1 ^ 2 = (cov (A '' K)).det * normSq x := by
  let M := LinearMap.toMatrix' A.toLinearMap
  have hm : A x = M.mulVec x := (LinearMap.toMatrix'_mulVec _ _).symm
  rw [image_cov hK hcov, Matrix.det_mul, Matrix.det_transpose, hm]
  simp only [M, Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, normSq, dotProduct, Fin.sum_univ_two]
  ring

theorem first_variance (hK : Body K) (hcov : cov K = 1) (hu : UnitDir u)
    (A : Plane ≃ₗ[ℝ] Plane) {c : ℝ} (hA : ∀ x, A x 0 = c * dotProduct u x) :
    cov (A '' K) 0 0 = c^2 := by
  change avg (A '' K) (fun x => x 0*x 0) = _
  rw [avg_image]
  simp_rw [hA, ← sq, mul_pow]
  rw [avg, integral_const_mul, mul_div_assoc]
  change c ^ 2 * avg K (fun x => dotProduct u x ^ 2) = _
  rw [PlanarVariance.second_eq_one hK hcov hu, mul_one]

def moment (S : Set Plane) (i j : ℕ) := avg S (fun p => p 0 ^ i * p 1 ^ j)

theorem weighted (hS : IsCompact S) (a b c : ℝ) :
    avg S (fun p => a * p 0 ^ 4 - b * (p 0 ^ 3 * p 1) + c * (p 0 ^ 2 * p 1 ^ 2)) =
    a * moment S 4 0 - b * moment S 3 1 + c * moment S 2 2 := by
  have ha : IntegrableOn (fun p : Plane => a * p 0 ^ 4) S volume :=
    ContinuousOn.integrableOn_compact hS (by fun_prop)
  have hb : IntegrableOn (fun p : Plane => b * (p 0 ^ 3 * p 1)) S volume :=
    ContinuousOn.integrableOn_compact hS (by fun_prop)
  have hc : IntegrableOn (fun p : Plane => c * (p 0 ^ 2 * p 1 ^ 2)) S volume :=
    ContinuousOn.integrableOn_compact hS (by fun_prop)
  simp only [moment, avg, pow_zero, mul_one, pow_one]
  have hab : IntegrableOn (fun p : Plane => a * p 0 ^ 4 - b * (p 0 ^ 3 * p 1)) S volume :=
    ha.sub hb
  rw [integral_add hab hc, integral_sub ha hb, integral_const_mul,
    integral_const_mul, integral_const_mul]
  ring

theorem invariant (hK : Body K) (hcov : cov K = 1) (hu : UnitDir u)
    (A : Plane ≃ₗ[ℝ] Plane) {c : ℝ} (hA : ∀ x, A x 0 = c * dotProduct u x) :
    let S := A '' K
    cov S 1 1 * moment S 4 0 - 2 * cov S 0 1 * moment S 3 1 +
      cov S 0 0 * moment S 2 2 = cov S 0 0 * (cov S).det * mixed K u := by
  dsimp only
  rw [← weighted (hK.linear_image A).compact, avg_image]
  let S := A '' K
  have point (x : Plane) :
      cov S 1 1 * A x 0 ^ 4 - 2 * cov S 0 1 * (A x 0 ^ 3 * A x 1) +
        cov S 0 0 * (A x 0 ^ 2 * A x 1 ^ 2) =
        cov S 0 0 * (cov S).det * (dotProduct u x ^ 2 * normSq x) := by
    calc
      _ = A x 0 ^ 2 * ((cov S).det * normSq x) := by
        rw [← mahalanobis hK hcov A x]
        ring
      _ = _ := by
        rw [hA, first_variance hK hcov hu A hA]
        ring
  have heq := funext point
  change avg K (fun x => cov S 1 1 * A x 0 ^ 4 - 2 * cov S 0 1 * (A x 0 ^ 3 * A x 1) +
    cov S 0 0 * (A x 0 ^ 2 * A x 1 ^ 2)) = _
  rw [heq]
  rw [avg, integral_const_mul, mul_div_assoc]
  rfl

theorem weighted_moments (hS : Body S) (hs : Strip S g)
    (hc : ContinuousOn g (Icc (-1 : ℝ) 1)) (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ g x) :
    let D := polarM1 0 g
    polarM1 2 g = D * cov S 0 0 ∧ polarM2 1 g g = D * cov S 0 1 ∧
    polarM3 0 g g g = D * cov S 1 1 ∧ polarM1 4 g = D * moment S 4 0 ∧
    polarM2 3 g g = D * moment S 3 1 ∧ polarM3 2 g g g = D * moment S 2 2 := by
  have hvol := area hS.compact hs hc hn
  have hd : 0 < polarM1 0 g := by linarith [hS.vol_pos]
  have core (i j : ℕ) (hp : (-1:ℝ)^i = (-1:ℝ)^j) :
      (∫ x in Icc (-1 : ℝ) 1, x^i * g x ^ (j+1))/(j+1 : ℝ) =
        polarM1 0 g * moment S i j := by
    unfold moment avg
    rw [monomial hS.compact hs hc hn i j hp, hvol]
    field_simp
  have h20 := core 2 0 (by norm_num)
  have h11 := core 1 1 rfl
  have h02 := core 0 2 (by norm_num)
  have h40 := core 4 0 (by norm_num)
  have h31 := core 3 1 (by norm_num)
  have h22 := core 2 2 rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [polarM1, cov, moment, sq] using h20
  · norm_num [polarM2, cov, moment, sq, mul_assoc] at h11 ⊢
    exact h11
  · norm_num [polarM3, cov, moment, pow_succ, mul_assoc] at h02 ⊢
    exact h02
  · simpa [polarM1, moment] using h40
  · norm_num [polarM2, moment, sq, mul_assoc] at h31 ⊢
    exact h31
  · norm_num [polarM3, moment, pow_succ, mul_assoc] at h22 ⊢
    exact h22

theorem gap_identity (hK : Body K) (hcov : cov K = 1) (hu : UnitDir u)
    (A : Plane ≃ₗ[ℝ] Plane) {c : ℝ} (hA : ∀ x, A x 0 = c * dotProduct u x)
    (hs : Strip (A '' K) g) (hc : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ g x) :
    planarGap g = (polarM1 0 g)^3 * c^2 * (cov (A '' K)).det * (14 - 5 * mixed K u) := by
  obtain ⟨hE,hG,hI,hF,hH,hJ⟩ := weighted_moments (hK.linear_image A) hs hc hn
  have h := invariant hK hcov hu A hA
  dsimp only at h
  rw [det_cov] at h
  unfold planarGap
  dsimp only
  rw [hE, hG, hI, hF, hH, hJ, ← first_variance hK hcov hu A hA, det_cov]
  linear_combination -5 * (polarM1 0 g)^3 * h

end GraphMoment

end Segments
