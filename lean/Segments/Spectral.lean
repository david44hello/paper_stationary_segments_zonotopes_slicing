-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section
namespace Segments

set_option autoImplicit false

namespace Spectral

-- Spectral formulas and the logarithmic bound in §2.
open Set Matrix Unitary

/-! ## The scalar inequality in §2 -/

private def logGap (a : ℝ) : ℝ :=
  a ^ 2 / 6 + a ^ 2 / (3 * (1 + a)) - (a - Real.log (1 + a))

private theorem hasDerivAt_logGap {a : ℝ} (ha : -1 < a) :
    HasDerivAt logGap (a ^ 3 / (3 * (1 + a) ^ 2)) a := by
  have hp : 0 < 1 + a := by linarith
  have hid := hasDerivAt_id' a
  have h₁ := hid.const_add 1
  have h₂ := hid.fun_pow 2
  have hd := ((h₂.div_const 6).add (h₂.div (h₁.const_mul 3) (by dsimp; positivity))).sub
    (hid.sub (h₁.log hp.ne'))
  convert hd using 1
  · rfl
  norm_num
  field_simp
  ring

/-- The scalar gap is minimized at zero on the full range of eigenvalues of H. -/
theorem eigen_log_remainder {a : ℝ} (ha : -1 < a) :
    a - Real.log (1 + a) ≤ a ^ 2 / 6 + a ^ 2 / (3 * (1 + a)) := by
  have h₀ : (-1 : ℝ) < 0 := by norm_num
  have hmin : IsMinOn logGap (Ioi (-1)) 0 := by
    apply isMinOn_Ioi_of_deriv (hasDerivAt_logGap h₀).continuousAt
    · exact fun _ hx => (hasDerivAt_logGap hx.1).differentiableAt.differentiableWithinAt
    · exact fun _ hx => (hasDerivAt_logGap (h₀.trans hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hasDerivAt_logGap hx.1).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        ((show Odd 3 by decide).pow_nonpos_iff.mpr hx.2.le) (by positivity)
    · intro x hx
      rw [(hasDerivAt_logGap (h₀.trans hx)).deriv]
      exact div_nonneg (pow_nonneg (le_of_lt hx) _) (by positivity)
  have hgap : logGap 0 ≤ logGap a := hmin ha
  simpa [logGap, sub_nonneg] using hgap

/-! ## A common orthogonal basis for C, H and J -/

variable {h : ℕ} {C : Mat h} (hc : C.PosDef)

/-- The eigenvalues of H in the eigenbasis of C. -/
def p (i : Fin h) : ℝ := hc.isHermitian.eigenvalues i - 1

/-- The eigenvalues of J in the same order as those of H. -/
def q (i : Fin h) : ℝ := 1 - (hc.isHermitian.eigenvalues i)⁻¹

theorem one_add_p (i : Fin h) : 1 + p hc i = hc.isHermitian.eigenvalues i :=
  add_sub_cancel _ _

theorem one_sub_q (i : Fin h) : 1 - q hc i = (hc.isHermitian.eigenvalues i)⁻¹ :=
  sub_sub_cancel _ _

theorem one_add_p_pos (i : Fin h) : 0 < 1 + p hc i := by
  rw [one_add_p]
  exact hc.eigenvalues_pos i

theorem neg_one_lt_p (i : Fin h) : -1 < p hc i := by
  linarith only [one_add_p_pos hc i]

theorem q_lt_one (i : Fin h) : q hc i < 1 := by
  rw [← sub_pos, one_sub_q]
  exact inv_pos.mpr (hc.eigenvalues_pos i)

theorem q_eq (i : Fin h) : q hc i = p hc i / (1 + p hc i) := by
  rw [one_add_p, p, q]
  have hp : 0 < hc.isHermitian.eigenvalues i := hc.eigenvalues_pos i
  field_simp

theorem p_eq (i : Fin h) : p hc i = q hc i / (1 - q hc i) := by
  rw [one_sub_q, p, q]
  have hp : 0 < hc.isHermitian.eigenvalues i := hc.eigenvalues_pos i
  field_simp

/-- Reconstruct a real matrix from its diagonal in the orthonormal eigenbasis of C. -/
def fromDiagonal (v : Vec h) : Mat h :=
  conjStarAlgAut ℝ _ hc.isHermitian.eigenvectorUnitary (diagonal v)

theorem fromDiagonal_eq (v : Vec h) :
    fromDiagonal hc v = (hc.isHermitian.eigenvectorUnitary : Mat h) * diagonal v *
      (hc.isHermitian.eigenvectorUnitary : Mat h)ᵀ := by
  rw [fromDiagonal, conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

theorem fromDiagonal_one : fromDiagonal hc (fun _ => 1) = 1 := by
  rw [fromDiagonal, diagonal_one, map_one]

theorem fromDiagonal_sub (v w : Vec h) :
    fromDiagonal hc v - fromDiagonal hc w = fromDiagonal hc (fun i => v i - w i) := by
  unfold fromDiagonal
  rw [← map_sub, diagonal_sub]

theorem fromDiagonal_mul (v w : Vec h) :
    fromDiagonal hc v * fromDiagonal hc w = fromDiagonal hc (fun i => v i * w i) := by
  unfold fromDiagonal
  rw [← map_mul, diagonal_mul_diagonal]

theorem trace_fromDiagonal (v : Vec h) : (fromDiagonal hc v).trace = ∑ i, v i := by
  rw [fromDiagonal, conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self,
    one_mul, trace_diagonal]

theorem det_fromDiagonal (v : Vec h) : (fromDiagonal hc v).det = ∏ i, v i := by
  rw [fromDiagonal, conjStarAlgAut_apply, det_mul, det_mul, mul_right_comm,
    ← det_mul, ← coe_star, coe_mul_star_self, det_one, one_mul, det_diagonal]

theorem diagonalize_C : C = fromDiagonal hc hc.isHermitian.eigenvalues :=
  hc.isHermitian.spectral_theorem

theorem diagonalize_inv :
    C⁻¹ = fromDiagonal hc (fun i => (hc.isHermitian.eigenvalues i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  calc
    _ = fromDiagonal hc hc.isHermitian.eigenvalues *
        fromDiagonal hc (fun i => (hc.isHermitian.eigenvalues i)⁻¹) :=
      congrArg (· * _) (diagonalize_C hc)
    _ = 1 := by
      rw [fromDiagonal_mul]
      simpa only [mul_inv_cancel₀ (hc.eigenvalues_pos _).ne'] using fromDiagonal_one hc

theorem diagonalize_H : C - 1 = fromDiagonal hc (p hc) := by
  exact (congrArg₂ (· - ·) (diagonalize_C hc) (fromDiagonal_one hc).symm).trans
    (fromDiagonal_sub hc _ _)

theorem diagonalize_J : 1 - C⁻¹ = fromDiagonal hc (q hc) := by
  exact (congrArg₂ (· - ·) (fromDiagonal_one hc).symm (diagonalize_inv hc)).trans
    (fromDiagonal_sub hc _ _)

/-- Unit directions shared by H and J, in the coordinates of `Segments.Vec`. -/
def eigenvector (i : Fin h) : Vec h := ⇑(hc.isHermitian.eigenvectorBasis i)

theorem normSq_eigenvector (i : Fin h) : normSq (eigenvector hc i) = 1 := by
  have hn := real_inner_self_eq_norm_sq (hc.isHermitian.eigenvectorBasis i)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    hc.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow] at hn
  exact hn

theorem fromDiagonal_mulVec (v : Vec h) (i : Fin h) :
    (fromDiagonal hc v).mulVec (eigenvector hc i) = v i • eigenvector hc i := by
  rw [fromDiagonal, eigenvector, conjStarAlgAut_apply, ← mulVec_mulVec,
    hc.isHermitian.star_eigenvectorUnitary_mulVec, ← mulVec_mulVec,
    diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', mulVec_smul,
    hc.isHermitian.eigenvectorUnitary_mulVec]

theorem mulVec_H (i : Fin h) :
    (C - 1).mulVec (eigenvector hc i) = p hc i • eigenvector hc i := by
  rw [diagonalize_H hc, fromDiagonal_mulVec]

theorem mulVec_J (i : Fin h) :
    (1 - C⁻¹).mulVec (eigenvector hc i) = q hc i • eigenvector hc i := by
  rw [diagonalize_J hc, fromDiagonal_mulVec]

/-! ## Traces and determinants -/

theorem trace_C : C.trace = ∑ i, (1 + p hc i) := by
  simp only [one_add_p]
  exact hc.isHermitian.trace_eq_sum_eigenvalues

theorem trace_inv : (C⁻¹).trace = ∑ i, (1 - q hc i) := by
  rw [diagonalize_inv hc, trace_fromDiagonal]
  simp only [one_sub_q]

theorem trace_H : (C - 1).trace = ∑ i, p hc i := by
  rw [diagonalize_H hc, trace_fromDiagonal]

theorem trace_J : (1 - C⁻¹).trace = ∑ i, q hc i := by
  rw [diagonalize_J hc, trace_fromDiagonal]

theorem trace_H_sq : ((C - 1) * (C - 1)).trace = ∑ i, p hc i ^ 2 := by
  rw [diagonalize_H hc, fromDiagonal_mul, trace_fromDiagonal]
  simp only [sq]

theorem trace_J_sq : ((1 - C⁻¹) * (1 - C⁻¹)).trace = ∑ i, q hc i ^ 2 := by
  rw [diagonalize_J hc, fromDiagonal_mul, trace_fromDiagonal]
  simp only [sq]

theorem trace_HJ : ((C - 1) * (1 - C⁻¹)).trace = ∑ i, p hc i * q hc i := by
  rw [diagonalize_H hc, diagonalize_J hc, fromDiagonal_mul, trace_fromDiagonal]

theorem det_C : C.det = ∏ i, (1 + p hc i) := by
  simp only [one_add_p]
  exact hc.isHermitian.det_eq_prod_eigenvalues

theorem det_inv : (C⁻¹).det = ∏ i, (1 - q hc i) := by
  rw [diagonalize_inv hc, det_fromDiagonal]
  simp only [one_sub_q]

theorem det_H : (C - 1).det = ∏ i, p hc i := by
  rw [diagonalize_H hc, det_fromDiagonal]

theorem det_J : (1 - C⁻¹).det = ∏ i, q hc i := by
  rw [diagonalize_J hc, det_fromDiagonal]

theorem log_det_C : Real.log C.det = ∑ i, Real.log (1 + p hc i) := by
  rw [det_C hc, Real.log_prod (fun i _ => (one_add_p_pos hc i).ne')]

theorem log_det_C_q : Real.log C.det = -∑ i, Real.log (1 - q hc i) := by
  rw [log_det_C hc]
  simp only [one_add_p, one_sub_q, Real.log_inv, Finset.sum_neg_distrib, neg_neg]

/-! ## Scalar shifts for the centered trace formulas of §6 -/

theorem fromDiagonal_const (s : ℝ) : fromDiagonal hc (fun _ => s) = s • (1 : Mat h) := by
  have he : (fun _ : Fin h => s) = s • (fun _ : Fin h => (1 : ℝ)) := by
    ext
    simp
  rw [he, fromDiagonal, diagonal_smul, map_smul, diagonal_one, map_one]

theorem trace_shifted_H_sq (s : ℝ) :
    ((C - 1 - s • (1 : Mat h)) * (C - 1 - s • (1 : Mat h))).trace =
      ∑ i, (p hc i - s) ^ 2 := by
  rw [diagonalize_H hc, ← fromDiagonal_const hc, fromDiagonal_sub,
    fromDiagonal_mul, trace_fromDiagonal]
  simp only [sq]

theorem trace_shifted_J_sq (t : ℝ) :
    ((1 - C⁻¹ - t • (1 : Mat h)) * (1 - C⁻¹ - t • (1 : Mat h))).trace =
      ∑ i, (q hc i - t) ^ 2 := by
  rw [diagonalize_J hc, ← fromDiagonal_const hc, fromDiagonal_sub,
    fromDiagonal_mul, trace_fromDiagonal]
  simp only [sq]

theorem trace_shifted_HJ (s t : ℝ) :
    ((C - 1 - s • (1 : Mat h)) * (1 - C⁻¹ - t • (1 : Mat h))).trace =
      ∑ i, (p hc i - s) * (q hc i - t) := by
  rw [diagonalize_H hc, diagonalize_J hc, ← fromDiagonal_const hc s,
    ← fromDiagonal_const hc t, fromDiagonal_sub, fromDiagonal_sub,
    fromDiagonal_mul, trace_fromDiagonal]

/-! ## Cross term and Cauchy–Schwarz -/

include hc

theorem isSymm_H : (C - 1).IsSymm := (hc.isHermitian.sub isHermitian_one).isSymm

theorem isSymm_J : (1 - C⁻¹).IsSymm := (isHermitian_one.sub hc.isHermitian.inv).isSymm

theorem mul_HJ : (C - 1) * (1 - C⁻¹) = (C - 1) - (1 - C⁻¹) := by
  rw [sub_mul, one_mul, mul_sub, mul_one, Matrix.mul_nonsing_inv C
    (isUnit_iff_ne_zero.mpr hc.det_pos.ne')]

theorem trace_HJ_eq : ((C - 1) * (1 - C⁻¹)).trace = (C - 1).trace - (1 - C⁻¹).trace := by
  rw [mul_HJ hc, trace_sub]

theorem trace_H_sq_nonneg : 0 ≤ ((C - 1) * (C - 1)).trace := by
  rw [trace_H_sq hc]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem trace_J_sq_nonneg : 0 ≤ ((1 - C⁻¹) * (1 - C⁻¹)).trace := by
  rw [trace_J_sq hc]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem trace_HJ_nonneg : 0 ≤ ((C - 1) * (1 - C⁻¹)).trace := by
  rw [trace_HJ hc]
  apply Finset.sum_nonneg
  intro i _
  rw [q_eq, ← mul_div_assoc, ← sq]
  exact div_nonneg (sq_nonneg _) (one_add_p_pos hc i).le

theorem trace_diff_nonneg : 0 ≤ (C - 1).trace - (1 - C⁻¹).trace :=
  trace_HJ_eq hc ▸ trace_HJ_nonneg hc

theorem trace_HJ_sq_le :
    ((C - 1) * (1 - C⁻¹)).trace ^ 2 ≤
      ((C - 1) * (C - 1)).trace * ((1 - C⁻¹) * (1 - C⁻¹)).trace := by
  rw [trace_HJ hc, trace_H_sq hc, trace_J_sq hc]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (p hc) (q hc)

theorem trace_diff_sq_le :
    ((C - 1).trace - (1 - C⁻¹).trace) ^ 2 ≤
      ((C - 1) * (C - 1)).trace * ((1 - C⁻¹) * (1 - C⁻¹)).trace := by
  rw [← trace_HJ_eq hc]
  exact trace_HJ_sq_le hc

/-! ## The log determinant bound in §2 -/

theorem trace_J_le_log_det : (1 - C⁻¹).trace ≤ Real.log C.det := by
  rw [trace_J hc, log_det_C hc]
  simp only [one_add_p]
  exact Finset.sum_le_sum fun i _ => Real.one_sub_inv_le_log_of_pos (hc.eigenvalues_pos i)

theorem log_det_le_trace_H : Real.log C.det ≤ (C - 1).trace := by
  rw [trace_H hc, log_det_C hc]
  simp only [one_add_p]
  exact Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hc.eigenvalues_pos i)

/-- The second inequality of (reverse), valid in every dimension. -/
theorem log_det_ge :
    Real.log C.det ≥ (C - 1).trace - ((C - 1) * (C - 1)).trace / 6 -
      ((C - 1).trace - (1 - C⁻¹).trace) / 3 := by
  rw [← trace_HJ_eq hc, trace_H hc, trace_H_sq hc, trace_HJ hc, log_det_C hc,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hr := eigen_log_remainder (neg_one_lt_p hc i)
  rw [q_eq, ← mul_div_assoc, ← sq, div_div, mul_comm (1 + p hc i) (3 : ℝ)]
  linarith only [hr]

end Spectral
end Segments
