-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Uniform
public import Segments.Variance

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Square

open PlanarVariance

variable {K : Set Plane} {u v w : Plane} {r : ℝ}

private theorem cube_add {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (cube 2) (fun x => f x + g x) = avg (cube 2) f + avg (cube 2) g := by
  have hfi := hf.continuousOn.integrableOn_compact (μ := volume) (cube_body 2).compact
  have hgi := hg.continuousOn.integrableOn_compact (μ := volume) (cube_body 2).compact
  unfold avg
  rw [integral_add hfi hgi, add_div]

private theorem cube_term (a : ℝ) (i j : ℕ) :
    avg (cube 2) (fun x => a * (x 0 ^ i * x 1 ^ j)) =
    a * (((1 - (-1 : ℝ) ^ (i+1)) / (i+1 : ℝ)) * ((1 - (-1 : ℝ) ^ (j+1)) / (j+1 : ℝ)) / 4) := by
  rw [← cube_two_avg]
  unfold avg
  rw [integral_const_mul, mul_div_assoc]

theorem quadratic (a b c : ℝ) :
    avg (cube 2) (fun x => a * x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2) =
      (a+c)/3 := by
  have e : (fun x : Plane => a * x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2) =
      fun x => a * (x 0 ^ 2 * x 1 ^ 0) + b * (x 0 ^ 1 * x 1 ^ 1) +
        c * (x 0 ^ 0 * x 1 ^ 2) := by funext; ring
  rw [e, cube_add, cube_add, cube_term, cube_term, cube_term] <;> try fun_prop
  norm_num
  ring

theorem quartic (a b c d e : ℝ) :
    avg (cube 2) (fun x => a * x 0 ^ 4 + b * x 0 ^ 3 * x 1 +
      c * x 0 ^ 2 * x 1 ^ 2 + d * x 0 * x 1 ^ 3 + e * x 1 ^ 4) =
      (a+e)/5 + c/9 := by
  have eq : (fun x : Plane => a * x 0 ^ 4 + b * x 0 ^ 3 * x 1 +
      c * x 0 ^ 2 * x 1 ^ 2 + d * x 0 * x 1 ^ 3 + e * x 1 ^ 4) =
      fun x => a * (x 0 ^ 4 * x 1 ^ 0) + b * (x 0 ^ 3 * x 1 ^ 1) +
        c * (x 0 ^ 2 * x 1 ^ 2) + d * (x 0 ^ 1 * x 1 ^ 3) +
        e * (x 0 ^ 0 * x 1 ^ 4) := by funext; ring
  rw [eq, cube_add, cube_add, cube_add, cube_add, cube_term, cube_term, cube_term,
    cube_term, cube_term] <;> try fun_prop
  norm_num
  ring

def diagonalMap (huv : Frame u v) (hr : 0 < r) : Plane ≃ₗ[ℝ] Plane where
  toFun x := (r/2*(x 0+x 1)) • u + (r/2*(x 0-x 1)) • v
  invFun y := ![(dotProduct u y + dotProduct v y)/r, (dotProduct u y - dotProduct v y)/r]
  map_add' := by
    intro x y
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' := by
    intro c x
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv x := by
    have hu : dotProduct u u = 1 := huv.1
    have hv : dotProduct v v = 1 := huv.2.1
    funext i
    fin_cases i <;>
      simp [dotProduct_add, dotProduct_smul, hu, hv, huv.2.2, (swap huv).2.2] <;>
      field_simp <;> ring
  right_inv y := by
    have hx := expand huv y
    refine Eq.trans ?_ hx.symm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 2 <;> field_simp <;> ring

theorem diamond_image (huv : Frame u v) (hr : 0 < r) :
    Diamond u v r = diagonalMap huv hr '' cube 2 := by
  ext x
  have hmem : x ∈ diagonalMap huv hr '' cube 2 ↔ (diagonalMap huv hr).symm x ∈ cube 2 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [LinearEquiv.symm_apply_apply]
    · exact fun h => ⟨_, h, LinearEquiv.apply_symm_apply _ _⟩
  rw [hmem]
  change |dotProduct u x| + |dotProduct v x| ≤ r ↔
    ![(dotProduct u x + dotProduct v x)/r, (dotProduct u x - dotProduct v x)/r] ∈ cube 2
  simp only [cube, mem_Icc, Pi.le_def, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, le_div_iff₀ hr, div_le_iff₀ hr]
  simp only [abs_eq_max_neg, neg_one_mul, one_mul]
  grind

theorem pull_u (huv : Frame u v) (hr : 0 < r) (x : Plane) :
    dotProduct u (diagonalMap huv hr x) = r/2 * (x 0 + x 1) := by
  have hu : dotProduct u u = 1 := huv.1
  change dotProduct u (_ • u + _ • v) = _
  simp [dotProduct_add, dotProduct_smul, hu, huv.2.2]

theorem pull_v (huv : Frame u v) (hr : 0 < r) (x : Plane) :
    dotProduct v (diagonalMap huv hr x) = r/2 * (x 0 - x 1) := by
  have hv : dotProduct v v = 1 := huv.2.1
  change dotProduct v (_ • u + _ • v) = _
  simp [dotProduct_add, dotProduct_smul, hv, (swap huv).2.2]

theorem radius_sq (hK : Body K) (hcov : cov K = 1)
    (huv : Frame u v) (hr : 0 < r) (hk : K = Diamond u v r) : r^2 = 6 := by
  have h := second_eq_one hK hcov huv.1
  rw [hk, diamond_image huv hr, avg_image] at h
  simp_rw [pull_u] at h
  have he : (fun x : Plane => (r/2*(x 0+x 1))^2) =
      fun x => (r^2/4)*x 0^2 + (r^2/2)*x 0*x 1 + (r^2/4)*x 1^2 := by funext; ring
  rw [he, quadratic] at h
  linarith

theorem diagonal_fourth (K : Set Plane) (hK : Body K) (hcov : cov K = 1)
    (u v : Plane) (r : ℝ) (huv : Frame u v) (hr : 0 < r) (hk : K = Diamond u v r) :
    fourth K u = 12/5 := by
  have hr2 := radius_sq hK hcov huv hr hk
  rw [fourth, hk, diamond_image huv hr, avg_image]
  simp_rw [pull_u]
  have he : (fun x : Plane => (r/2*(x 0+x 1))^4) =
      fun x => (r^4/16)*x 0^4 + (r^4/4)*x 0^3*x 1 + (3*r^4/8)*x 0^2*x 1^2 +
        (r^4/4)*x 0*x 1^3 + (r^4/16)*x 1^4 := by funext; ring
  rw [he, quartic, show r^4 = 36 by rw [show 4 = (2:ℕ)*2 by decide, pow_mul, hr2]; norm_num]
  norm_num

theorem pull_norm (huv : Frame u v) (hr : 0 < r) (hr2 : r^2 = 6) (x : Plane) :
    normSq (diagonalMap huv hr x) = 3*(x 0^2+x 1^2) := by
  rw [normSq_eq huv, pull_u, pull_v]
  linear_combination (x 0^2/2+x 1^2/2)*hr2

theorem mixed_eq (hK : Body K) (hcov : cov K = 1) (hs : Square K) (hw : UnitDir w) :
    mixed K w = 14 / 5 := by
  obtain ⟨u, v, r, huv, hr, hk⟩ := hs
  have hr2 := radius_sq hK hcov huv hr hk
  let a := r/2*(dotProduct w u + dotProduct w v)
  let b := r/2*(dotProduct w u - dotProduct w v)
  have hp (x : Plane) : dotProduct w (diagonalMap huv hr x) = a*x 0 + b*x 1 := by
    change dotProduct w (_ • u + _ • v) = _
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, a, b]
    ring
  have h2 := second_eq_one hK hcov hw
  rw [hk, diamond_image huv hr, avg_image] at h2
  simp_rw [hp] at h2
  have he : (fun x : Plane => (a*x 0 + b*x 1)^2) =
      fun x => a^2*x 0^2 + (2*a*b)*x 0*x 1 + b^2*x 1^2 := by funext; ring
  rw [he, quadratic] at h2
  rw [mixed, hk, diamond_image huv hr, avg_image]
  simp_rw [hp, pull_norm huv hr hr2]
  have eq : (fun x : Plane => (a*x 0 + b*x 1)^2 * (3*(x 0^2+x 1^2))) =
      fun x => (3*a^2)*x 0^4 + (6*a*b)*x 0^3*x 1 +
        (3*(a^2+b^2))*x 0^2*x 1^2 + (6*a*b)*x 0*x 1^3 + (3*b^2)*x 1^4 := by
    funext
    ring
  rw [eq, quartic]
  linarith only [h2]

end Square

/-- Theorem 1.3 follows from Theorem 1.4 and Lemma A.1. -/
theorem planar_variance (hm : PlanarMixed) (hg : Marginal) : PlanarVariance :=
  planarVariance_of_mixed_marginal hm hg Square.diagonal_fourth

end Segments
