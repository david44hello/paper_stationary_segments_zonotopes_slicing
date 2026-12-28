-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.HermiteMajorant
public import Segments.Spectral

@[expose] public section
noncomputable section
namespace Segments

set_option autoImplicit false

namespace Hermite

-- The Section 6 necessary inequality for a positive definite matrix C.
open Spectral

variable {h : ℕ} {C : Mat h} {r a b A B D u z M N : ℝ}

/-- Sum of F over the eigenvalues of J in the common eigenbasis. -/
theorem sum_F (hc : C.PosDef) (b : ℝ) :
    ∑ i, F b (q hc i) =
      (C - 1).trace - Real.log C.det - b * ((C - 1) * (C - 1)).trace := by
  rw [trace_H hc, log_det_C_q hc, trace_H_sq hc]
  simp only [F, ← p_eq hc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum, sub_neg_eq_add]

/-- The matrix form of the quadratic majorant, prior to bounding j. -/
theorem trace_majorant (hc : C.PosDef) (hh : 2 ≤ h) (hr : 0 < r) (hr1 : r < 1)
    (hq : ∀ i, |q hc i| ≤ r) (ha : a = r / h)
    (hb : b ≤ (2 + r) * (1 - r) ^ 2 / (6 * (1 + r)))
    (hA : leading b r a ≤ A) (hB : B = F' b (-a) + 2 * a * A)
    (hD : h * (F b (-a) + a * F' b (-a) + a ^ 2 * A) ≤ D) :
    (C - 1).trace - Real.log C.det - b * ((C - 1) * (C - 1)).trace ≤
      A * ((1 - C⁻¹) * (1 - C⁻¹)).trace + B * (1 - C⁻¹).trace + D := by
  rw [← sum_F hc, trace_J_sq hc, trace_J hc]
  exact sum_majorant hh hr hr1 ha hb hA hB hD hq

theorem log_det_le (hc : C.PosDef) (hdet : C.det ≤ 1 / u) :
    Real.log C.det ≤ -Real.log u := by
  simpa only [one_div, Real.log_inv] using Real.log_le_log hc.det_pos hdet

/-- Under the assumed determinant bound the quadratic log cost improves the bound for j. -/
theorem trace_J_le (hc : C.PosDef) (hr : 0 < r) (hr1 : r < 1)
    (hq : ∀ i, |q hc i| ≤ r) (hdet : C.det ≤ 1 / u) :
    (1 - C⁻¹).trace ≤ -Real.log u - ((1 - C⁻¹) * (1 - C⁻¹)).trace / (2 * (1 + r)) := by
  rw [le_sub_iff_add_le, trace_J hc, trace_J_sq hc]
  refine le_trans ?_ (log_det_le hc hdet)
  rw [log_det_C_q hc]
  exact sum_log_lower hr hr1 hq

/-- Eliminate j using B ≥ 0. Only the positive part of the new coefficient of
the J moment is charged against its upper bound N. -/
private theorem combine {cost j m n : ℝ} (hz : 0 < z) (hb₀ : 0 ≤ b) (hB₀ : 0 ≤ B)
    (hn : 0 ≤ n) (hM : m / z ≤ M) (hN : n / z ≤ N)
    (hF : cost - b * m ≤ A * n + B * j + D)
    (hj : j ≤ -Real.log u - n / (2 * (1 + r))) :
    cost / z ≤ b * M + max (A - B / (2 * (1 + r))) 0 * N + B * (-Real.log u) / z + D / z := by
  calc
    _ ≤ (b * m + (A - B / (2 * (1 + r))) * n + B * (-Real.log u) + D) / z := by
      apply div_le_div_of_nonneg_right _ hz.le
      have h := mul_le_mul_of_nonneg_left hj hB₀
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [hF, h]
    _ = b * (m / z) + (A - B / (2 * (1 + r))) * (n / z) + B * (-Real.log u) / z + D / z := by
      ring
    _ ≤ _ := by
      have hpen := mul_le_mul (le_max_left (A - B / (2 * (1 + r))) 0) hN
        (div_nonneg hn hz.le) (le_max_right _ _)
      exact add_le_add_left (add_le_add_left
        (add_le_add (mul_le_mul_of_nonneg_left hM hb₀) hpen) _) _

/-- The stronger form bounding the normalized trace minus log determinant directly.
Here D is C_* and M, N are any upper bounds for the normalized second moments. -/
theorem deficit_le (hc : C.PosDef) (hh : 2 ≤ h) (hz : 0 < z)
    (hr : 0 < r) (hr1 : r < 1) (hq : ∀ i, |q hc i| ≤ r) (ha : a = r / h)
    (hb₀ : 0 ≤ b) (hb : b ≤ (2 + r) * (1 - r) ^ 2 / (6 * (1 + r)))
    (hA : leading b r a ≤ A) (hB : B = F' b (-a) + 2 * a * A) (hB₀ : 0 ≤ B)
    (hD : h * (F b (-a) + a * F' b (-a) + a ^ 2 * A) ≤ D)
    (hdet : C.det ≤ 1 / u)
    (hM : ((C - 1) * (C - 1)).trace / z ≤ M)
    (hN : ((1 - C⁻¹) * (1 - C⁻¹)).trace / z ≤ N) :
    ((C - 1).trace - Real.log C.det) / z ≤
      b * M + max (A - B / (2 * (1 + r))) 0 * N + B * (-Real.log u) / z + D / z :=
  combine hz hb₀ hB₀ (trace_J_sq_nonneg hc) hM hN
    (trace_majorant hc hh hr hr1 hq ha hb hA hB hD) (trace_J_le hc hr hr1 hq hdet)

/-- Equation (hermite) of Section 6 with the paper's explicit G_*. The premises
are the trace lower bound L, the determinant and moment bounds, the radius bound,
and the stated conditions on the interpolation parameters. -/
theorem eq_hermite {β y x e : ℝ} (hc : C.PosDef) (hh : 2 ≤ h)
    (hx : 0 < x) (hy : 0 ≤ y) (hu : u = 1 - x * y) (hz : z = x ^ 2)
    (hL : β * y + u * x * e ≤ (C - 1).trace / x)
    (hr : 0 < r) (hr1 : r < 1) (hq : ∀ i, |q hc i| ≤ r) (ha : a = r / h)
    (hb₀ : 0 ≤ b) (hb : b ≤ (2 + r) * (1 - r) ^ 2 / (6 * (1 + r)))
    (hA : leading b r a ≤ A) (hB : B = F' b (-a) + 2 * a * A) (hB₀ : 0 ≤ B)
    (hD : h * (F b (-a) + a * F' b (-a) + a ^ 2 * A) ≤ D)
    (hdet : C.det ≤ 1 / u)
    (hM : ((C - 1) * (C - 1)).trace / z ≤ M)
    (hN : ((1 - C⁻¹) * (1 - C⁻¹)).trace / z ≤ N) :
    G β y x u e ≤
      b * M + max (A - B / (2 * (1 + r))) 0 * N + B * (-Real.log u) / z + D / z := by
  have hz₀ : 0 < z := hz.symm ▸ pow_pos hx 2
  have hu₀ := one_div_pos.mp (hc.det_pos.trans_le hdet)
  calc
    _ ≤ ((C - 1).trace + Real.log u) / z := G_le hx hy hu₀ hu hz hL
    _ ≤ ((C - 1).trace - Real.log C.det) / z :=
      div_le_div_of_nonneg_right (by linarith only [log_det_le hc hdet]) hz₀.le
    _ ≤ _ := deficit_le hc hh hz₀ hr hr1 hq ha hb₀ hb hA hB hB₀ hD hdet hM hN

end Hermite
end Segments
