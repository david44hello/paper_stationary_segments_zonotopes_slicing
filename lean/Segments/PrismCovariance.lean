-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ZonotopeAffine
public import Segments.Uniform

@[expose] public section
noncomputable section
namespace Segments

set_option autoImplicit false
open Set MeasureTheory

/-! Positive definiteness of the uniform second moment in all dimensions. -/

variable {n : ℕ} {K : Set (Vec n)}

theorem quad_cov_eq_avg_sq (hK : IsCompact K) (v : Vec n) :
    quad (cov K) v = avg K (fun x => dotProduct v x ^ 2) := by
  have expand (g : Vec n → ℝ) (hg : Continuous g) :
      avg K (fun x => dotProduct v x * g x) =
        ∑ i, v i * avg K (fun x => x i * g x) := by
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
    exact Zono.avg_sum hK v (fun i x => x i * g x) fun i => (continuous_apply i).mul hg
  have hc : Continuous (fun x : Vec n => dotProduct v x) :=
    continuous_const.dotProduct continuous_id
  simp only [sq]
  rw [quad, Matrix.dotProduct_mulVec, dotProduct_comm, expand _ hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hi := expand (fun x => x i) (continuous_apply i)
  rw [← show (fun x : Vec n => dotProduct v x * x i) = (fun x => x i * dotProduct v x)
    from funext fun _ => mul_comm _ _, hi]
  rfl

/-- A nonzero linear form vanishes only on a null hyperplane. -/
theorem Body.avg_dotProduct_sq_pos (hK : Body K) {v : Vec n} (hv : v ≠ 0) :
    0 < avg K (fun x => dotProduct v x ^ 2) := by
  let l : Vec n →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ v
  have hker : LinearMap.ker l ≠ ⊤ := by
    intro heq
    have hm : v ∈ LinearMap.ker l := heq.symm ▸ Submodule.mem_top
    exact hv (dotProduct_self_eq_zero.mp (LinearMap.mem_ker.mp hm))
  have hnull := Measure.addHaar_submodule volume (LinearMap.ker l) hker
  have hpos : 0 < volume (K \ (LinearMap.ker l : Set (Vec n))) := by
    rw [measure_sdiff_null hnull]
    exact Measure.measure_pos_of_nonempty_interior volume hK.full
  have hc : Continuous (fun x : Vec n => dotProduct v x ^ 2) :=
    (continuous_const.dotProduct continuous_id).pow 2
  refine div_pos ?_ hK.vol_pos
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (hc.continuousOn.integrableOn_compact hK.compact)).mpr
  refine hpos.trans_le (measure_mono ?_)
  exact fun x hx => ⟨pow_ne_zero 2 (show dotProduct v x ≠ 0 from hx.2), hx.1⟩

/-- The covariance of every full-dimensional symmetric body is positive definite. -/
theorem Body.cov_posDef (hK : Body K) : (cov K).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · show (cov K).conjTranspose = cov K
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, cov, Matrix.of_apply]
    exact congrArg (avg K) (funext fun _ => mul_comm _ _)
  · intro v hv
    rw [show star v = v from funext fun i => star_trivial (v i)]
    change 0 < quad (cov K) v
    rw [quad_cov_eq_avg_sq hK.compact]
    exact hK.avg_dotProduct_sq_pos hv

end Segments
