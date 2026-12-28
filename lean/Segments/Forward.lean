-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ForwardMoments
public import Segments.Conditional

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false

namespace Chord.Forward

variable {h : ℕ} {Q : Set (Vec h)} {m r : Vec h → ℝ} {b : ℝ}

/-! Section 2, the forward comparison. We first test an arbitrary symmetric
horizontal matrix N and a vertical coefficient a. The trace identity from
stationarity is used only in the specializations. -/

/-- Conditional forward variance bound for the test with blocks N and a. -/
theorem conditional_variance (hh : 2 ≤ h) (hb : 0 < b) (hD : Data Q m r b)
    (hK : Body (band Q m r)) (hcov : cov (band Q m r) = 1)
    (hp : Published.VarianceBound)
    (N : Mat h) (hN : N.IsSymm) (a : ℝ) :
    let H := cov Q - 1
    let R := fun x => r x / avg Q r
    let W := avg Q (fun x => 1 / R x) - 1
    let t := 1 - avg Q (fun x => r x ^ 2) / 3
    let K := High.K ((h : ℝ) + 1)
    let μ := High.μ ((h : ℝ) + 1)
    let α := avg Q (fun x => R x * (4 * r x ^ 4 / 45 + 4 * m x ^ 2 * r x ^ 2 / 3))
    ((N * H).trace + a * (avg Q (fun x => m x ^ 2) - t)) ^ 2 ≤
      W * (K * ((N * N).trace + a ^ 2) - μ * (N.trace + a) ^ 2 - α * a ^ 2) := by
  let R := fun x => r x / avg Q r
  have hR : ∀ x ∈ Q, 0 < R x := fun x hx =>
    div_pos (hb.trans_le (hD.width x hx)) (avg_r_pos hb hD)
  have iR : IntegrableOn R Q := int_data hD (fun _ _ u => u / avg Q r) (by fun_prop)
  have iM : IntegrableOn (fun x => R x * center N a m r x) Q := by
    simpa only [pow_one] using int_weighted_center hD N a 1
  have hc := weighted_cauchy hD.body hR (avg_R hb hD)
    (weighted_mean_zero hb hD hK hcov N a) iR (int_reciprocal hb hD)
    (int_center hD N a) iM (int_weighted_center hD N a 2)
  rw [avg_center hD] at hc
  have hv := uniform_variance hp (by omega : 1 ≤ h+1) hK hcov (block N a) (block_symm hN a)
  rw [variance_decomposition hb hD hK hcov, block_trace_sq, block_trace,
    Nat.cast_add, Nat.cast_one, mul_comm (a ^ 2)] at hv
  exact hc.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hv) (W_nonneg hb hD))

/-- The hypothesis `htest` of `Segments.conditional_trace_estimate`, with the
full conditional variance correction. -/
theorem htest (hh : 2 ≤ h) (hb : 0 < b) (hD : Data Q m r b)
    (hK : Body (band Q m r)) (hcov : cov (band Q m r) = 1)
    (hp : Published.VarianceBound)
    (hstat : (cov Q - 1).trace =
      3 * (1 - avg Q (fun x => r x ^ 2) / 3) - avg Q (fun x => m x ^ 2)) :
    let H := cov Q - 1
    let R := fun x => r x / avg Q r
    let W := avg Q (fun x => 1 / R x) - 1
    let t := 1 - avg Q (fun x => r x ^ 2) / 3
    let K := High.K ((h : ℝ) + 1)
    let μ := High.μ ((h : ℝ) + 1)
    let α := avg Q (fun x => R x * (4 * r x ^ 4 / 45 + 4 * m x ^ 2 * r x ^ 2 / 3))
    let S := (H * H).trace
    let ℓ := H.trace
    ∀ x a : ℝ, (S + x * ℓ + a * (2 * t - ℓ)) ^ 2 ≤
      W * (K * (S + 2 * x * ℓ + (h : ℝ) * x ^ 2 + a ^ 2)
        - μ * (ℓ + (h : ℝ) * x + a) ^ 2 - α * a ^ 2) := by
  dsimp only
  intro x a
  let H := cov Q - 1
  let t := 1 - avg Q (fun x => r x ^ 2) / 3
  have hs : H.IsSymm := (cov_symm Q).sub Matrix.isSymm_one
  have hd : avg Q (fun x => m x ^ 2) - t = 2 * t - H.trace := by
    change H.trace = 3 * t - _ at hstat
    linarith only [hstat]
  have hv := conditional_variance hh hb hD hK hcov hp (H + x • (1 : Mat h))
    (hs.add (Matrix.isSymm_one.smul x)) a
  dsimp only at hv
  rw [shift_pair, shift_trace_sq, shift_trace, hd] at hv
  exact hv

/-- Equation (trace), obtained by testing the identity in dimension h+1. -/
theorem trace_bound (hh : 2 ≤ h) (hb : 0 < b) (hD : Data Q m r b)
    (hK : Body (band Q m r)) (hcov : cov (band Q m r) = 1)
    (hp : Published.VarianceBound)
    (hstat : (cov Q - 1).trace =
      3 * (1 - avg Q (fun x => r x ^ 2) / 3) - avg Q (fun x => m x ^ 2)) :
    let R := fun x => r x / avg Q r
    let W := avg Q (fun x => 1 / R x) - 1
    let t := 1 - avg Q (fun x => r x ^ 2) / 3
    let K := High.K ((h : ℝ) + 1)
    let μ := High.μ ((h : ℝ) + 1)
    let α := avg Q (fun x => R x * (4 * r x ^ 4 / 45 + 4 * m x ^ 2 * r x ^ 2 / 3))
    4 * t ^ 2 ≤ (((h : ℝ) + 1) * (K - ((h : ℝ) + 1) * μ) - α) * W := by
  have hv := conditional_variance hh hb hD hK hcov hp 1 Matrix.isSymm_one 1
  dsimp only at hv ⊢
  simp only [one_mul, one_pow, Matrix.trace_one, Fintype.card_fin, hstat] at hv
  convert hv using 1 <;> ring

/-- Apply the scalar trace estimate with a chosen lower bound F for the
conditional correction. -/
theorem conditional_trace (hh : 2 ≤ h) (hb : 0 < b) (hD : Data Q m r b)
    (hK : Body (band Q m r)) (hcov : cov (band Q m r) = 1)
    (hp : Published.VarianceBound)
    (hstat : (cov Q - 1).trace =
      3 * (1 - avg Q (fun x => r x ^ 2) / 3) - avg Q (fun x => m x ^ 2))
    {F : ℝ}
    (hF : F ≤ avg Q (fun x => r x / avg Q r *
      (4 * r x ^ 4 / 45 + 4 * m x ^ 2 * r x ^ 2 / 3)))
    (hden : High.K ((h : ℝ) + 1) - (1 + High.η ((h : ℝ) + 1)) * F ≠ 0) :
    let H := cov Q - 1
    let W := avg Q (fun x => 1 / (r x / avg Q r)) - 1
    let t := 1 - avg Q (fun x => r x ^ 2) / 3
    let K := High.K ((h : ℝ) + 1)
    let η := High.η ((h : ℝ) + 1)
    let lam := F / (K - (1 + η) * F)
    (H * H).trace + (2 * t - H.trace) ^ 2 + 4 * η * t ^ 2 +
      lam * (H.trace - 2 * (1 + η) * t) ^ 2 ≤ K * W := by
  have hn : 0 ≤ (h : ℝ) + 1 := by positivity
  exact conditional_trace_estimate (h := (h : ℝ)) (μ := High.μ ((h : ℝ) + 1))
    (High.K_pos hn).le (W_nonneg hb hD) hF (High.K_sub_bounds hn).1.ne' hden
    (htest hh hb hD hK hcov hp hstat)

end Chord.Forward
end Segments
