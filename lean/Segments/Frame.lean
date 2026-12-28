-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

namespace Segments

open Set MeasureTheory

namespace PlanarVariance

variable {K : Set Plane} {u v : Plane} {N : Mat 2} {b a : ℝ}

/-! ## Frames and real symmetric matrices -/

theorem swap (h : Frame u v) : Frame v u :=
  ⟨h.2.1, h.1, (dotProduct_comm v u).trans h.2.2⟩

/-- In two dimensions orthonormal rows give an inverse by transposition. -/
theorem expand (h : Frame u v) (x : Plane) :
    x = dotProduct u x • u + dotProduct v x • v := by
  let P : Mat 2 := Matrix.of ![u, v]
  have hP : P * P.transpose = 1 := by
    have hu : dotProduct u u = 1 := h.1
    have hv : dotProduct v v = 1 := h.2.1
    have huv := h.2.2
    have hvu := (swap h).2.2
    simp only [dotProduct, Fin.sum_univ_two] at hu hv huv hvu
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, hu, hv, huv, hvu]
  calc
    x = P.transpose.mulVec (P.mulVec x) := by
      rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hP, Matrix.one_mulVec]
    _ = _ := by
      funext i
      simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem normSq_eq (h : Frame u v) (x : Plane) :
    normSq x = dotProduct u x ^ 2 + dotProduct v x ^ 2 := by
  unfold normSq
  conv_lhs => lhs; rw [expand h x]
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, sq, sq]

/-- A slope for the first eigenvector. The diagonal case allows slope zero. -/


private theorem avg_add (hK : Body K) {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg K (fun x => f x + g x) = avg K f + avg K g := by
  have hfi : IntegrableOn f K volume := hf.continuousOn.integrableOn_compact hK.compact
  have hgi : IntegrableOn g K volume := hg.continuousOn.integrableOn_compact hK.compact
  unfold avg
  rw [integral_add hfi hgi, add_div]

private theorem avg_mul (K : Set Plane) (c : ℝ) (f : Plane → ℝ) :
    avg K (fun x => c * f x) = c * avg K f := by
  unfold avg
  rw [integral_const_mul, mul_div_assoc]

/-- The second moment of every unit coordinate is one. -/
theorem second_eq_one (hK : Body K) (hcov : cov K = 1) (hu : UnitDir u) :
    avg K (fun x => dotProduct u x ^ 2) = 1 := by
  have hc (i j : Fin 2) : avg K (fun x => x i * x j) = if i = j then 1 else 0 := by
    change cov K i j = _
    rw [hcov, Matrix.one_apply]
  have e : (fun x : Plane => dotProduct u x ^ 2) =
      fun x => u 0 ^ 2 * (x 0 * x 0) + (2 * u 0 * u 1) * (x 0 * x 1) +
        u 1 ^ 2 * (x 1 * x 1) := by
    funext x
    simp only [dotProduct, Fin.sum_univ_two]
    ring
  rw [e, avg_add hK, avg_add hK, avg_mul K (u 0 ^ 2), avg_mul K (2 * u 0 * u 1),
    avg_mul K (u 1 ^ 2), hc, hc, hc] <;> try fun_prop
  simpa [UnitDir, normSq, dotProduct, Fin.sum_univ_two, sq] using hu


end PlanarVariance
end Segments
