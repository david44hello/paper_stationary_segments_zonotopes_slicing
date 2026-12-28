/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Analysis.SpecialFunctions.Beta.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Euler's beta integrals, in real-valued form

Mathlib defines Euler's beta function `ProbabilityTheory.beta` by the Gamma quotient, and proves
that it is the value of `Complex.betaIntegral`, the complex-valued interval integral of
`t ^ (a - 1) * (1 - t) ^ (b - 1)` over `[0, 1]`. This file records the real-variable facts about
the real-valued beta integrand `t ^ (a - 1) * (1 - t) ^ (b - 1)` that a real-analysis consumer
needs: its interval integrability between any two real points, the value `Β(a, b)` of its
integral over `[0, 1]`, the derivative of the kernel `t ^ a * (1 - t) ^ b` it primitivises, and
the splitting of the integrand that raises the second parameter by one. Two parameter identities
for `Β` itself — symmetry and the unit step in the first parameter — are recorded alongside.

It also records Euler's *second* beta integral, the half-line form
`∫ x in Ioi 0, x ^ (a - 1) * (1 + x) ^ (-(a + b)) = Β(a, b)`, together with its integrability
statement, and specialises it to the Cauchy-type kernel `(1 + x ^ 2) ^ (-s)` on the whole line.

These are the analytic prerequisites of
`TauCeti/Analysis/SpecialFunctions/IncompleteBeta/Basic.lean`;
`TauCeti/Probability/Distributions/Beta/Basic.lean` uses the beta integral for its moment formula,
and `TauCeti/Probability/Distributions/StudentT/Basic.lean` normalizes its density with the
`(1 + x ^ 2) ^ (-s)` form of the second integral. See
`TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin` for the rational Mellin integrals.

## Main results

* `BoundedContinuousFunction.continuous_integral_rpow_mul_one_sub_rpow_mul` — the beta kernel
  integral against a bounded continuous function is continuous in the two positive shapes;
* `ProbabilityTheory.continuous_one_div_beta` — `1 / Β(a, b)` is continuous in the two positive
  shapes;
* `TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow` — interval integrability of the beta
  integrand between any two real points, and
  `TauCeti.intervalIntegrable_rpow_neg_mul_one_sub_rpow_neg` — the same on `[0, 1]` for the
  weakly singular kernel `t ^ (-b) * (1 - t) ^ (-a)` with `a, b < 1`;
* `TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow` — interval integrability of a product
  of two power singularities `|x - p| ^ α * |x - q| ^ β` with exponents greater than `-1`;
* `TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff` — the sharp integrability criterion at both
  endpoints of the unit interval;
* `TauCeti.integral_rpow_mul_one_sub_rpow` — Euler's beta integral,
  `∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (b - 1) = Β(a, b)`;
* `TauCeti.integrableOn_Ioo_sub_rpow_mul_sub_rpow` and
  `TauCeti.integral_Ioo_sub_rpow_mul_sub_rpow` — the beta integral on an arbitrary interval,
  `∫ v in (c, w), (v - c) ^ (a - 1) * (w - v) ^ (b - 1) = Β(a, b) (w - c) ^ (a + b - 1)`,
  obtained by the affine substitution `v = c + (w - c) u`;
* `TauCeti.hasDerivAt_rpow_mul_one_sub_rpow` — the derivative of `t ^ a * (1 - t) ^ b`;
* `TauCeti.integral_rpow_mul_one_sub_rpow_add_one_right` — raising the second parameter by one
  splits the integral as a difference;
* `TauCeti.mul_beta_sub_add_one`, `TauCeti.mul_beta_sub` — the coefficient identities
  `p Β(p - s, s + 1) = Γ(s + 1) Γ(p - s) / Γ(p) = s Β(s, p - s)`;
* `TauCeti.gamma_add_one_mul_gamma_sub_div_gamma_pos` — positivity of that coefficient for
  `0 < s < p`, and `TauCeti.gamma_one_add_one_mul_gamma_sub_one_div_gamma` — its value
  `(p - 1)⁻¹` at `s = 1`;
* `TauCeti.intervalIntegrable_one_sub_rpow_rpow` and `TauCeti.integral_one_sub_rpow_rpow` — the
  power-substituted form `∫ t in 0..1, (1 - t ^ p) ^ (b - 1) = Β(p⁻¹, b) / p` of the beta
  integral, obtained by substituting `u = t ^ p`;
* `TauCeti.integrableOn_Ioo_one_sub_sq_rpow` and
  `TauCeti.integral_Ioo_one_sub_sq_rpow` — integrability and the value of the symmetric form
  `∫ x in (-1, 1), (1 - x²) ^ (a - 1) = Β(1/2, a)`;
* `TauCeti.integrableOn_rpow_mul_one_add_rpow_iff` and
  `TauCeti.integral_rpow_mul_one_add_rpow` — Euler's second beta integral and its sharp
  integrability criterion,
  `∫ x in Ioi 0, x ^ (a - 1) * (1 + x) ^ (-(a + b)) = Β(a, b)`;
* `TauCeti.integral_rpow_mul_one_add_sq_rpow` — the radial form
  `∫ y in Ioi 0, y ^ (s - 1) * (1 + y ^ 2) ^ (-r / 2) = Β(s / 2, (r - s) / 2) / 2` of the second
  integral, obtained by substituting `u = y ^ 2`;
* `TauCeti.inv_sq_smul_rpow_mul_one_add_rpow` — the change-of-variables identity relating the first
  and second beta-integral kernels under the chart `u ↦ u / (1 - u)`;
* `TauCeti.integrable_one_add_sq_rpow`, `TauCeti.integral_one_add_sq_rpow`,
  `TauCeti.integrable_one_add_sq_div_rpow`, and `TauCeti.integral_one_add_sq_div_rpow` — the
  Cauchy-type kernel `(1 + x ^ 2 / ν) ^ (-s)` is integrable on the line for `0 < ν` and
  `1 / 2 < s`, with total mass `√ν * Β(1 / 2, s - 1 / 2)`;
* `TauCeti.lintegral_ofReal_one_add_sq_rpow` and `TauCeti.lintegral_ofReal_one_add_sq_rpow_lt_top`
  — for `1 / 2 < s` the lower integral of `(1 + x ^ 2) ^ (-s)` is the finite value of its integral;
* `TauCeti.integrable_sq_add_sq_rpow` and `TauCeti.integral_sq_add_sq_rpow` — the Cauchy-type
  kernel `(x ^ 2 + b ^ 2) ^ (-s)` is integrable on the line for `b ≠ 0` and `1 / 2 < s`, with
  total mass `|b| ^ (1 - 2 s) * Β(1 / 2, s - 1 / 2)`;
* `ProbabilityTheory.beta_comm` — symmetry of `Β`;
* `ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self` — Legendre's duplication
  formula as a relation between `Β(1/2, a)` and `Β(a, a)`;
* `ProbabilityTheory.beta_one_half_one_half` — the value `Β(1/2, 1/2) = π`;
* `ProbabilityTheory.beta_one_half_mul_beta_sub_one` — by the duplication formula,
  `Β(1/2, s - 1/2) Β(s - 1, s) = π / ((s - 1) 4 ^ (s - 1))` for `s > 1`;
* `ProbabilityTheory.beta_one_right_of_forall_ne`, `ProbabilityTheory.beta_one_left_of_forall_ne`
  — the values `Β(a, 1) = Β(1, a) = 1 / a` for `a` not a negative integer, with the simp forms
  `ProbabilityTheory.beta_one_right` and `ProbabilityTheory.beta_one_left` for `0 ≤ a`;
* `ProbabilityTheory.beta_add_one_left` — the unit step `Β(a + 1, b) = a / (a + b) * Β(a, b)`,
  and `ProbabilityTheory.beta_add_one_right`, the same step in the second parameter;
* `ProbabilityTheory.beta_add_one_sub_one_div` and `ProbabilityTheory.beta_add_two_sub_two_div` —
  the ratios `Β(a + 1, b - 1) / Β(a, b) = a / (b - 1)` and
  `Β(a + 2, b - 2) / Β(a, b) = a (a + 1) / ((b - 1) (b - 2))`;
* `ProbabilityTheory.beta_three_halves_three_halves` — the value `Β(3/2, 3/2) = π / 8`.
* `ProbabilityTheory.tendsto_natCast_mul_beta_atTop` — `n Β(n, s) → 0` along the natural numbers
  for `s > 1`;
* `ProbabilityTheory.natCast_mul_beta_natCast_inv_eq_choose` — the binomial coefficient
  `(m * Β(m, n))⁻¹ = (n + m - 1).choose m` at natural parameters with `m > 0`.

## Implementation notes

The proof of `TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow` transposes the argument of
Mathlib's `Complex.betaIntegral_convergent` and `Complex.betaIntegral_convergent_left` to the
real-valued setting: split `[0, 1]` at `1 / 2` and handle each endpoint singularity with
`intervalIntegral.intervalIntegrable_rpow'` against a factor that is continuous there, obtaining
the right half from the left one by the reflection `t ↦ 1 - t`; outside `[0, 1]` the factor
not being integrated is continuous, so the same lemma gives the remaining pieces. The proof of
`TauCeti.integral_rpow_mul_one_sub_rpow` adapts the normalization argument for
`ProbabilityTheory.betaMeasure` in Mathlib, `ProbabilityTheory.lintegral_betaPDF_eq_one`:
descend from `Complex.betaIntegral` by taking real parts.

The substitution `u = t ^ p` carries the open unit interval onto itself and is run through
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`, like the changes of variables below.

The chart `u ↦ u / (1 - u)` carries `(0, 1)` onto `(0, ∞)` and turns the first integrand into
the second; its substitution and integrability formulas come from `Analysis.Calculus.RealCharts`.
The chart `t ↦ √t` carries `(0, ∞)` onto itself and turns `(1 + x ^ 2) ^ (-s)` into the
second integrand with first parameter `1 / 2`, using
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`.
Full-line integrability is an instance of Mathlib's
`integrable_rpow_neg_one_add_norm_sq`, and the integral value folds the two halves of the line
together with `integral_comp_abs`. This symmetry identity is an equality of Bochner integrals
and does not assert integrability.

## References

* [NIST Digital Library of Mathematical Functions, §5.12](https://dlmf.nist.gov/5.12).
-/

public section

namespace TauCeti

open Filter _root_.MeasureTheory ProbabilityTheory Set

variable {a b x : ℝ}

/-- Euler's beta integral, in real-valued interval form: for positive parameters the integral of
`t ^ (a - 1) * (1 - t) ^ (b - 1)` over `[0, 1]` is `Β(a, b)`. -/
theorem integral_rpow_mul_one_sub_rpow (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) = beta a b := by
  rw [beta_eq_betaIntegralReal a b ha hb, Complex.betaIntegral,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ⟨ht0, ht1⟩ ↦ ?_
    norm_cast
    rw [← Complex.ofReal_cpow, ← Complex.ofReal_cpow, RCLike.re_to_complex,
      Complex.re_mul_ofReal, Complex.ofReal_re]
    all_goals linarith
  · convert! Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1), IntegrableOn]

/-! ### The power substitution `u = t ^ p` -/

/-! ### Euler's second beta integral -/

end TauCeti

namespace ProbabilityTheory

variable {a b : ℝ}

/-- Euler's beta function is symmetric in its two parameters. -/
theorem beta_comm (a b : ℝ) : beta a b = beta b a := by
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, mul_comm (Real.Gamma a), add_comm a b]

/-- The unit step of Euler's beta function in its first parameter. -/
theorem beta_add_one_left (ha : a ≠ 0) (hab : a + b ≠ 0) :
    beta (a + 1) b = a / (a + b) * beta a b := by
  have hshift : a + 1 + b = a + b + 1 := by ring
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, hshift, Real.Gamma_add_one ha,
    Real.Gamma_add_one hab]
  field_simp

end ProbabilityTheory
