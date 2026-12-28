-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

namespace Segments

/-- The conditional trace estimate of §2, equation `eq:cond`.

Here `h` is the horizontal dimension, `S = tr(H²)`,
`ℓ = tr(H)`, and `K` is the quadratic variance constant.
The hypothesis `htest` is the conditional variance inequality
restricted to the block matrices `diag(H + x I, a)`. -/
theorem conditional_trace_estimate
    {h S ℓ t K μ W α F : ℝ}
    (hK : 0 ≤ K)
    (hW : 0 ≤ W)
    (hF : F ≤ α)
    (hμ : K - (h + 1) * μ ≠ 0)
    (hden : K - (1 + μ / (K - (h + 1) * μ)) * F ≠ 0)
    (htest : ∀ x a : ℝ,
      (S + x * ℓ + a * (2 * t - ℓ)) ^ 2 ≤
        W * (K * (S + 2 * x * ℓ + h * x ^ 2 + a ^ 2)
          - μ * (ℓ + h * x + a) ^ 2
          - α * a ^ 2)) :
    let η := μ / (K - (h + 1) * μ)
    let lam := F / (K - (1 + η) * F)
    S + (2 * t - ℓ) ^ 2 + 4 * η * t ^ 2
      + lam * (ℓ - 2 * (1 + η) * t) ^ 2 ≤ K * W := by
  let η := μ / (K - (h + 1) * μ)
  let lam := F / (K - (1 + η) * F)

  have hη : η * (K - (h + 1) * μ) = μ := by
    exact div_mul_cancel₀ μ hμ

  have hlam : lam * (K - (1 + η) * F) = F := by
    exact div_mul_cancel₀ F hden

  -- The explicit test matrix is diag(H + x I, a).
  let d := 2 * t - ℓ
  let q := d + 2 * η * t
  let y := lam * q
  let x := η * (2 * t + y)
  let a := d + x + y

  -- T = tr N, B = tr(N²), P = tr(N Δ).
  let T := ℓ + h * x + a
  let B := S + 2 * x * ℓ + h * x ^ 2 + a ^ 2
  let P := S + x * ℓ + a * d

  -- Cancellation of the trace correction.
  have hx : K * x = μ * T := by
    dsimp only [T, a, x, d]
    linear_combination (2 * t + y) * hη

  -- Cancellation of the vertical correction.
  have hy : K * y = F * a := by
    dsimp only [a, x, y, q]
    linear_combination (d + 2 * η * t) * hlam

  -- Evaluate the quadratic form at the chosen test.
  have hquad :
      K * B - μ * T ^ 2 - F * a ^ 2 = K * P := by
    calc
      K * B - μ * T ^ 2 - F * a ^ 2 =
          K * P + (K * x - μ * T) * T
            + (K * y - F * a) * a := by
              dsimp only [B, P, T, a]
              ring
      _ = K * P := by
            simp only [hx, hy, sub_self, zero_mul, add_zero]

  -- Evaluate the pairing with Δ.
  have hpair :
      P = S + (2 * t - ℓ) ^ 2 + 4 * η * t ^ 2
        + lam * (ℓ - 2 * (1 + η) * t) ^ 2 := by
    dsimp only [P, a, x, y, q, d]
    ring

  -- Apply the conditional inequality, weakening α to F.
  have hsq : P ^ 2 ≤ K * W * P := by
    calc
      P ^ 2 ≤ W * (K * B - μ * T ^ 2 - α * a ^ 2) :=
        htest x a
      _ ≤ W * (K * B - μ * T ^ 2 - F * a ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hW
        exact sub_le_sub le_rfl
          (mul_le_mul_of_nonneg_right hF (sq_nonneg a))
      _ = K * W * P := by
        rw [hquad]
        ring

  -- No division by P or W is required.
  have hle : P ≤ K * W := by
    apply le_of_not_gt
    intro hlt
    have hpos : 0 < P :=
      lt_of_le_of_lt (mul_nonneg hK hW) hlt
    rw [pow_two] at hsq
    exact (not_lt_of_ge hsq)
      (mul_lt_mul_of_pos_right hlt hpos)

  exact le_trans (le_of_eq hpair.symm) hle

end Segments
