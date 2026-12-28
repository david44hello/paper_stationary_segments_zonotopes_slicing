/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Analysis.MeanInequalities. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Mean inequalities

This file collects classical inequalities complementing `Mathlib.Analysis.MeanInequalities`.

For nonnegative weights `w i` summing to `1`, the weighted geometric mean
`G(a) = ∏ i, a i ^ w i` of a nonnegative family is superadditive:

`G(a) + G(b) ≤ G(a + b)`.

Since `G` is also positively homogeneous, this says that the weighted geometric mean is concave on
the nonnegative orthant. Applied to the eigenvalues of a positive semidefinite matrix `M` with
equal weights, it gives `1 + det M ^ (1 / n) ≤ det (1 + M) ^ (1 / n)`, the core of Minkowski's
determinant inequality (`Matrix.PosSemidef.det_rpow_add_det_rpow_le`).

The proof divides by `a i + b i` and applies the inequality of arithmetic and geometric means
`Real.geom_mean_le_arith_mean_weighted` to the two normalized families, whose weighted means add
up to at most `1`.

Minkowski's inequality also holds for unconditional sums of `ℝ≥0∞`-valued families over an
arbitrary index type, with no summability hypotheses: infinite sums and infinite terms are allowed.
Mathlib states it for finite sums (`ENNReal.Lp_add_le`) and for summable `ℝ≥0`-valued families
(`NNReal.Lp_add_le_tsum`); the `ℝ≥0∞` form follows from the finite one by taking the supremum over
finite partial sums. It is the counting-measure case of `ENNReal.lintegral_Lp_add_le`, stated
without measure theory. It gives the triangle inequality for gauges defined as `ℓᵖ` sums in `ℝ≥0∞`,
such as the Hilbert–Schmidt energy of an operator. Hölder's inequality holds for such sums in the
same way, extending `ENNReal.inner_le_Lp_mul_Lq` and `NNReal.inner_le_Lp_mul_Lq_tsum`. The `ℓᵖ`
norm of such a family is antitone in the exponent, which gives the inclusions between Schatten
classes of operators; over a finite set the comparison reverses at the cost of a power of the
number of terms (`Real.Lp_le_card_rpow_mul_Lq_of_nonneg`). A double sum of `a j * b k` over the
band `|j - k| < L` is bounded by
`2 L` times the `ℓ²` norms of `a` and `b`, the form of Cauchy–Schwarz used to pair almost
orthogonal Littlewood–Paley blocks.

Mathlib states the two-point weighted AM-GM inequality in `ℝ≥0∞` with `ℝ≥0` weights
(`ENNReal.geom_mean_le_arith_mean2_weighted`); it is restated here for the real weights `1 - θ`
and `θ`, as they appear in interpolation inequalities such as Prékopa–Leindler.

The two-point weighted AM-GM inequality is also restated after normalizing by positive scalars
`a` and `b`: `A ^ (1 - θ) * B ^ θ ≤ ((1 - θ) * (A / a) + θ * (B / b)) * (a ^ (1 - θ) * b ^ θ)`,
strictly when `0 < θ < 1` and `A / a ≠ B / b`. This is the form used to compare volumes of
hyperplane sections in the Kneser–Süss equality argument for Brunn–Minkowski.

The triangle inequality for the Euclidean norm on `ℝ²`, applied to finitely many coordinate pairs
`(a i, b i)`, reads `√((∑ a i) ^ 2 + (∑ b i) ^ 2) ≤ ∑ √(a i ^ 2 + b i ^ 2)`. It bounds a norm
defined as the Euclidean combination of two component norms, each subadditive, such as the norm
of a higher-order Sobolev space.

Maclaurin's inequalities `S_l^k ≤ S_k^l` between the elementary symmetric means
`S_j = σ_j(s) / binom(card s, j)` of a multiset `s` (`Multiset.esymm_div_choose_pow_le_pow`) take
over `ℝ` the equivalent root form `S_l^{1/l} ≤ S_k^{1/k}` for `1 ≤ k ≤ l`, on the cone
`σ_1, …, σ_l > 0` and for nonnegative reals. The closed nonnegative orthant lies in the closure of
the cone, and on its boundary part `σ_l` vanishes. At `k = 1` and `l = card s` this is the
inequality of arithmetic and geometric means.

## Main statements

* `Real.prod_rpow_add_prod_rpow_le_prod_add_rpow`: the weighted geometric mean is superadditive.
* `Real.prod_rpow_inv_card_add_le`: the same at equal weights `1 / n`, and
  `Real.multiset_prod_map_rpow_inv_card_add_le` for families indexed by a multiset.
* `Real.concaveOn_prod_rpow`: the geometric mean is concave on the nonnegative orthant.
* `Real.sq_add_sq_le_rpow_mul_rpow`: two interpolation bounds combine into one for the Euclidean
  norms of the pairs.
* `Real.geom_mean_le_arith_mean2_weighted_div_mul`,
  `Real.geom_mean_lt_arith_mean2_weighted_div_mul`: two-point weighted AM-GM after normalizing
  by positive scalars, with the strict form.
* `Real.sqrt_sum_sq_add_sum_sq_le_sum_sqrt`: the triangle inequality in the plane for finite
  sums of coordinate pairs.
* `Real.sqrt_sum_le_sqrt_sum_add_sqrt_sum`: Minkowski's inequality for square roots of finite
  sums, `√(∑ c i) ≤ √(∑ a i) + √(∑ b i)` when `√(c i) ≤ √(a i) + √(b i)` termwise and `a`, `b`
  are nonnegative.
* `Real.le_div_add_rpow_mul_of_le_add_mul_rpow_mul_rpow`: absorption of a power `M^θ`, `θ < 1`,
  in a bound `M ≤ A + B M^θ N^(1 - θ)`.
* `Real.mul_rpow_mul_rpow_le_half_add`: Young's inequality
  `K X^θ F^(1 - θ) ≤ F / 2 + (2 K)^(1/θ) X`, which absorbs half of `F`.
* `Real.mul_rpow_sub_one_le_sub_one_mul_rpow_add_one`: Young's inequality with the conjugate
  exponent `p / (p - 1)`, in the form `p x^(p - 1) ≤ (p - 1) x^p + 1` for `1 < p` and `0 ≤ x`.
* `Real.sq_le_four_mul_mul_of_forall_le`: minimizing over `r > 0`, a bound `d ≤ a / r + r b`
  for every `r > 0` gives `d ^ 2 ≤ 4 a b`, as in pointwise interpolation inequalities.
* `Real.mul_rpow_one_add_le_mul_sq_add`: Young's inequality
  `x y^(1 + θ) ≤ ν y^2 + ν^(1 - q) x^q`, `q = 2 / (1 - θ)`, `-1 ≤ θ < 1`, which absorbs `ν y^2`.
* `Real.mul_le_mul_rpow_add_div_mul_rpow`: Young's inequality with a parameter,
  `a b ≤ ε a ^ p + (p ε) ^ (1 - q) / q * b ^ q` for conjugate exponents `p` and `q`.
* `ENNReal.geom_mean_le_arith_mean2_weighted_ofReal`: two-point weighted AM-GM in `ℝ≥0∞` with
  the real weights `1 - θ` and `θ`.
* `ENNReal.geom_mean_eq_arith_mean2_weighted_ofReal_iff`: its equality case, `a = b`, for
  `0 < θ < 1` and finite `a` and `b`.
* `ENNReal.Lp_add_le_tsum`: Minkowski's inequality for unconditional sums in `ℝ≥0∞`.
* `ENNReal.inner_le_Lp_mul_Lq_tsum`: Hölder's inequality for unconditional sums in `ℝ≥0∞`.
* `TauCeti.sq_tsum_le_tsum_inv_mul_tsum_mul_sq`: the weighted Cauchy–Schwarz inequality
  `(∑' i, a i) ^ 2 ≤ (∑' i, (w i)⁻¹) * ∑' i, w i * a i ^ 2` for weights `w i ≠ 0, ∞`.
* `ENNReal.Lq_le_Lp_tsum`: the `ℓᵖ` norm of an `ℝ≥0∞`-valued family is antitone in `p`.
* `ENNReal.sum_rpow_le_rpow_card_rpow_mul_sum`: conversely, for `0 < ρ ≤ 1`,
  `∑ i ∈ s, x i ^ ρ ≤ (#s ^ (1 / ρ - 1) * ∑ i ∈ s, x i) ^ ρ`.
* `ENNReal.tsum_sum_mul_le_of_card_le`: Cauchy–Schwarz for a banded double sum in `ℝ≥0∞`.
* `Real.Lp_le_mul_Lp_of_nonneg`: termwise domination `0 ≤ f i ≤ c * g i` bounds the finite
  `ℓᵖ` expression of `f` by `c` times that of `g`.
* `Real.Lp_const_of_nonneg`: the finite `ℓᵖ` expression of a constant `t ≥ 0` over `s` is
  `#s ^ (1 / p) * t`.
* `Real.inner_le_weight_mul_sq_mul_Lp_of_nonneg`: Hölder's inequality with the three exponents
  `p / (p - 1)`, `2 p` and `2 p`, bounding `∑ w f` by the first and second moments of the weight
  `w` and the `2 p`-th moment of `f`.
* `Real.prod_le_sqrt_sum_sq_div_sqrt_card_pow`: AM-GM comparing a product of nonnegative
  numbers with their root mean square, `∏ i ∈ s, σ i ≤ (√(∑ i ∈ s, σ i ^ 2) / √#s) ^ #s`, and
  its equality case `Real.prod_eq_sqrt_sum_sq_div_sqrt_card_pow_iff` (all `σ i` agree).
* `Real.prod_le_sum_div_card_pow`: AM-GM with natural powers,
  `∏ i ∈ s, a i ≤ ((∑ i ∈ s, a i) / #s) ^ #s` for nonnegative `a i`.
* `Multiset.esymm_div_choose_rpow_le_rpow`,
  `Multiset.esymm_div_choose_rpow_le_rpow_of_nonneg`: Maclaurin's inequalities in root form, on
  the cone `σ_1, …, σ_l > 0` and for nonnegative reals.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press
  1952, Chapter II (§2.22 for Maclaurin's inequalities).
-/

public section

namespace ENNReal

open scoped ENNReal

/-- The weighted AM-GM inequality in `ℝ≥0∞` for the real weights `1 - θ` and `θ`:
`a ^ (1 - θ) * b ^ θ ≤ ofReal (1 - θ) * a + ofReal θ * b` for `0 ≤ θ ≤ 1`. -/
theorem geom_mean_le_arith_mean2_weighted_ofReal {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (a b : ℝ≥0∞) : a ^ (1 - θ) * b ^ θ ≤ ENNReal.ofReal (1 - θ) * a + ENNReal.ofReal θ * b := by
  have h := geom_mean_le_arith_mean2_weighted (1 - θ).toNNReal θ.toNNReal a b <| by
    rw [← Real.toNNReal_add (sub_nonneg.2 hθ₁) hθ₀, sub_add_cancel, Real.toNNReal_one]
  rwa [Real.coe_toNNReal _ (sub_nonneg.2 hθ₁), Real.coe_toNNReal _ hθ₀] at h

end ENNReal


