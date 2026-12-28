-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Gamma

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false

namespace Chord.Forward

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b : ℝ}

/-! Block diagonal quadratic tests in the coordinates of Chord.band,
where the vertical coordinate comes first. -/

def block (N : Mat h) (a : ℝ) : Mat (h+1) :=
  Matrix.of (Fin.cons (α := fun _ => Vec (h+1)) (Fin.cons a (fun _ => 0))
    (fun i => Fin.cons 0 (N i)))

theorem block_symm {N : Mat h} (hN : N.IsSymm) (a : ℝ) : (block N a).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [block]
  exact hN.apply _ _

theorem block_trace (N : Mat h) (a : ℝ) : (block N a).trace = N.trace + a := by
  simp [Matrix.trace, Fin.sum_univ_succ, block, add_comm]

theorem block_trace_sq (N : Mat h) (a : ℝ) :
    (block N a * block N a).trace = (N * N).trace + a ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, block, sq, add_comm]

theorem block_quad (N : Mat h) (a : ℝ) (x : Vec h) (y : ℝ) :
    quad (block N a) (Fin.cons y x) = quad N x + a * y ^ 2 := by
  simp [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, block]
  ring

theorem quad_cont (N : Mat h) : Continuous (quad N) := by
  unfold quad Matrix.mulVec dotProduct
  fun_prop

theorem cov_symm (Q : Set (Vec h)) : (cov Q).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  simp [cov, mul_comm]

private theorem avg_sum (hQ : Body Q) (F : Fin h → Vec h → ℝ) (hF : ∀ i, Continuous (F i)) :
    avg Q (fun x => ∑ i, F i x) = ∑ i, avg Q (F i) := by
  unfold avg
  rw [integral_finsetSum _ (fun i _ => (hF i).continuousOn.integrableOn_compact hQ.compact),
    Finset.sum_div]

/-- The base need not be isotropic. -/
theorem avg_quad (hQ : Body Q) (N : Mat h) :
    avg Q (quad N) = (N * cov Q).trace := by
  have he : quad N = fun x => ∑ i, ∑ j, N i j * (x j * x i) := by
    funext x
    simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, avg_sum hQ (fun i x => ∑ j, N i j * (x j * x i)) (by intros; fun_prop)]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [avg_sum hQ (fun j x => N i j * (x j * x i)) (by intros; fun_prop)]
  simp only [Matrix.diag_apply, Matrix.mul_apply, cov, Matrix.of_apply, avg,
    integral_const_mul, mul_div_assoc]

theorem shift_trace (H : Mat h) (x : ℝ) :
    (H + x • (1 : Mat h)).trace = H.trace + (h : ℝ) * x := by
  simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, mul_comm]

theorem shift_trace_sq (H : Mat h) (x : ℝ) :
    ((H + x • (1 : Mat h)) * (H + x • (1 : Mat h))).trace =
      (H * H).trace + 2 * x * H.trace + (h : ℝ) * x ^ 2 := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  ring

theorem shift_pair (H : Mat h) (x : ℝ) :
    ((H + x • (1 : Mat h)) * H).trace = (H * H).trace + x * H.trace := by
  rw [add_mul, Matrix.smul_mul, one_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

end Chord.Forward
end Segments
