/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Analysis.SpecialFunctions.Pow.Integral. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
-- `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals` is imported privately: it supplies
-- `not_integrableOn_Ioi_rpow`, used only inside the proof of
-- `TauCeti.lintegral_ofReal_rpow_Ioi`.
-- `Mathlib.Analysis.SpecialFunctions.Integrals.Basic` is imported privately: it supplies the
-- interval integral of `t ^ s`, used only inside the proof of
-- `TauCeti.lintegral_ofReal_rpow_Ioo`.
-- `TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables` is imported privately: it supplies
-- `setLIntegral_comp_preimage_of_map_eq_smul`, used only inside the proof of
-- `TauCeti.setLIntegral_comp_mul_left_mul_rpow`.
-- `TauCeti.MeasureTheory.Integral.Lebesgue.Basic` is imported privately: it supplies
-- `exists_measurable_le_lintegral_rpow_eq`, used only inside the proof of
-- `MeasureTheory.Measure.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul`.

/-!
# Lower integrals of a real power, and the layer cake formula in `ℝ≥0∞`

This file collects the two lower integrals of `t ↦ t ^ s` on a half-line that the real
interpolation method needs, and uses them to transport Mathlib's layer cake formula from
real-valued to `ℝ≥0∞`-valued functions.

For `-1 < s` the function `t ↦ t ^ s` is integrable near `0` and not integrable near `∞`, and the
two computations below are the two halves of that dichotomy:
`TauCeti.lintegral_ofReal_rpow_Ioo` evaluates `∫⁻ t in (0, a), t ^ s` to the expected
antiderivative for such an `s`, while `TauCeti.lintegral_ofReal_rpow_Ioi` records that
`∫⁻ t in (0, ∞), t ^ s` diverges — the latter for *every* exponent `s`, since a power that is
integrable at the origin is not integrable at infinity and conversely.

`TauCeti.lintegral_indicator_ofReal_rpow_Ioi` packages the two together as the single formula the
real interpolation method uses: the integral over `(0, ∞)` of `t ^ s` cut off at the height where
`c * t` reaches a threshold `a : ℝ≥0∞`, which is the finite antiderivative when `a` is finite and
`∞` when it is not.

`TauCeti.lintegral_indicator_le_ofReal_rpow_Ioi` is the companion over the complementary region,
where `c * t` has already passed the threshold. There the roles of the two endpoints are
exchanged: the integral converges at infinity and diverges at the origin, so the exponent range is
`s < -1` and the value is `∞` exactly when the threshold is `0`. The two together are what the
real interpolation method between two finite exponents integrates against, the first for the part
of a function above a height and the second for the part below it.
`TauCeti.lintegral_indicator_ofReal_mul_rpow_lt_le` and
`TauCeti.lintegral_indicator_le_ofReal_mul_rpow_le` bound the same two integrals when the linear
threshold `c * t` is replaced by a power `c * t ^ γ` of either sign; this is the height at which
off-diagonal interpolation splits a function.

The layer cake formula `∫⁻ u ^ p = p * ∫⁻ t in (0, ∞), ν {u > t} * t ^ (p - 1)` is in Mathlib as
`MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`, but only for a nonnegative *real-valued*
`u`. Analysis in `ℝ≥0∞` — where the operators of interpolation theory naturally land, since a
supremum of averages such as the Hardy–Littlewood maximal function is defined without any
finiteness hypothesis — needs the version for `u : β → ℝ≥0∞`, which is
`TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul` below. The superlevel sets there are cut
at the `ℝ≥0∞`-valued threshold `ENNReal.ofReal t`, which is what distinguishes the statement from
Mathlib's.

The passage between the two is by `ENNReal.toReal`, which is faithful exactly where `u` is finite.
Where `u = ∞` on a set of positive measure both sides are `∞`: the left because `u ^ p = ∞`
there, and the right because every superlevel set then has measure at least that of `{u = ∞}`,
and `∫⁻ t in (0, ∞), t ^ (p - 1)` diverges. That is where `TauCeti.lintegral_ofReal_rpow_Ioi` is
used, and it is why the statement needs no finiteness hypothesis on `u`.

Finally, for `γ > 1` and a height `K > 0`, the primitive of `γ (min (t⁺, K)) ^ (γ - 1)` is a `C¹`
function with bounded derivative that agrees with `t ^ γ` on `[0, K]`. Composing a Sobolev
function with it is the standard way to raise a truncated positive part to the power `γ` without
leaving the Sobolev space.

## Main declarations

* `TauCeti.lintegral_ofReal_rpow_Ioo`: `∫⁻ t in (0, a), t ^ s = a ^ (s + 1) / (s + 1)` for
  `-1 < s` and `0 ≤ a`.
* `TauCeti.lintegral_ofReal_rpow_Ioo_eq_top`: `∫⁻ t in (0, a), t ^ s = ∞` for `s ≤ -1` and
  `0 < a`.
* `TauCeti.lintegral_ofReal_pow_Ioo`: `∫⁻ t in (0, a), t ^ k = a ^ (k + 1) / (k + 1)` for a natural
  number `k` and `0 ≤ a`.
* `TauCeti.lintegral_ofReal_rpow_Ioi`: `∫⁻ t in (0, ∞), t ^ s = ∞`, for every `s`.
* `TauCeti.lintegral_ofReal_rpow_Ioi_of_lt`: `∫⁻ t in (c, ∞), t ^ s = -c ^ (s + 1) / (s + 1)` for
  `s < -1` and `0 < c`.
* `TauCeti.eLpNorm_indicator_rpow`: the `L^r` norm of `t ^ a` on `(0, ∞)` restricted to a measurable
  set `S` is `(∫_{S ∩ (0, ∞)} t ^ (a r)) ^ (1 / r)`.
* `TauCeti.lintegral_indicator_ofReal_rpow_Ioi`: the same integral truncated at the height where
  `c * t` reaches `a : ℝ≥0∞`, evaluated to `c ^ (-(s + 1)) / (s + 1) * a ^ (s + 1)`.
* `TauCeti.lintegral_indicator_le_ofReal_rpow_Ioi`: the integral over the complementary region,
  where `c * t` is at least `a`, evaluated to `c ^ (-(s + 1)) / (-(s + 1)) * a ^ (s + 1)` for
  `s < -1`.
* `TauCeti.lintegral_indicator_ofReal_mul_rpow_lt_le` and
  `TauCeti.lintegral_indicator_le_ofReal_mul_rpow_le`: the same two integrals cut off by the power
  threshold `c * t ^ γ` instead of `c * t`, for either sign of `γ`.
* `TauCeti.setLIntegral_Ioi_rpow_mul_ite_le`: an upper bound for the kernel `t ^ (-s - 1)`
  restricted by a linear threshold, with constant and linear weights.

* `TauCeti.setLIntegral_Ioo_mul_rpow_le_inv_two_mul_add`: the rescaling step of a good-`λ`
  estimate, bounding `∫₀ᴺ m(t) t^(p-1) dt` by half of itself plus a layer cake integral.
* `TauCeti.setLIntegral_Ioc_ite_rpow_le`: an upper-tail bound for a negative power restricted by
  a linear threshold.
* `TauCeti.setLIntegral_Ioc_rpow_mul_ite_le`: the same bound with constant and linear weights.
* `TauCeti.setLIntegral_comp_mul_left_mul_rpow`: the substitution `t = c s` in a lower integral
  against the weight `t ^ q`.
* `TauCeti.sigmaFinite_restrict_pos_of_measure_lt_ne_top`: if every superlevel set
  `{f > 1 / (n + 1)}` has finite measure, then `μ` restricted to `{f > 0}` is σ-finite.
* `TauCeti.lintegral_lintegral_comp_eq_mul_lintegral_rpow`: integrating a monotone kernel
  `K t (f x)` with `∫₀^∞ K t y dt = C y ^ p` in the height `t` gives `C ∫ f ^ p dμ`, on an arbitrary
  measure space.
* `TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul`: the layer cake formula for an
  `ℝ≥0∞`-valued function.
* `MeasureTheory.Measure.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul`:
  the upper layer-cake inequality for an `ℝ≥0∞`-valued function without a measurability assumption.
* `TauCeti.lintegral_ofReal_rpow_le_lintegral_meas_lt_mul`: the upper layer-cake inequality
  specialized to an almost everywhere nonnegative real function without a measurability assumption.
* `TauCeti.lintegral_rpow_le_of_measure_lt_le_rpow_mul`: a power tail bound
  `ν {u > t} ≤ t ^ (-ε) W` above a level `m` bounds `∫⁻ u ^ p` for `p < ε`.
* `TauCeti.lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow`: **Kolmogorov's inequality**
  `∫⁻ u ^ p ∂ν ≤ ε / (ε - p) W ^ (p / ε) ν(univ) ^ (1 - p / ε)` under the tail bound at every
  height.
* `TauCeti.exists_contDiff_deriv_eq_rpow`: a `C¹` primitive of `γ (min (t⁺, K)) ^ (γ - 1)` with
  bounded derivative, vanishing on `(-∞, 0]` and dominating `(min (t⁺, K)) ^ γ`.
* `TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top`: a function with finite positive
  power integral is carried by a σ-finite part of the measure.

## References

* L. Grafakos, *Classical Fourier Analysis*, Proposition 1.1.4.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Set
open scoped ENNReal

variable {s : ℝ}

/-- The lower integral of `t ^ s` over `(0, ∞)` diverges, for every exponent `s`: the power fails
to be integrable at the origin or at infinity, according as `s ≤ -1` or `-1 < s`. -/
theorem lintegral_ofReal_rpow_Ioi (s : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) = ∞ := by
  by_contra hne
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ => t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg ht.le s
  exact not_integrableOn_Ioi_rpow s
    ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).1 hne)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞} {p : ℝ}

variable {β : Type*} [MeasurableSpace β]

/-- **The layer cake formula** for an `ℝ≥0∞`-valued function: for `0 < p`,

`∫⁻ u ^ p ∂ν = p * ∫⁻ t in (0, ∞), ν {u > t} * t ^ (p - 1)`,

where the superlevel set is cut at the threshold `ENNReal.ofReal t`.

This is `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul` for a function that is allowed to
take the value `∞`; no finiteness hypothesis is needed, because both sides are `∞` as soon as
`{u = ∞}` has positive measure. -/
theorem lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (ν : Measure β) {u : β → ℝ≥0∞}
    (hu : AEMeasurable u ν) {p : ℝ} (hp : 0 < p) :
    ∫⁻ y, u y ^ p ∂ν = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (p - 1)) := by
  rcases eq_or_ne (ν {y | u y = ∞}) 0 with hnull | hnull
  · -- `u` is finite almost everywhere, so `ENNReal.toReal` transports Mathlib's formula.
    have hfin : ∀ᵐ y ∂ν, u y ≠ ∞ := by rw [ae_iff]; simpa using hnull
    have hg : AEMeasurable (fun y => (u y).toReal) ν := hu.ennreal_toReal
    have hnn : 0 ≤ᵐ[ν] fun y => (u y).toReal := .of_forall fun _ => ENNReal.toReal_nonneg
    have hL : ∫⁻ y, u y ^ p ∂ν = ∫⁻ y, ENNReal.ofReal ((u y).toReal ^ p) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfin] with y hy
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hy]
    rw [hL, lintegral_rpow_eq_lintegral_meas_lt_mul ν hnn hg hp]
    refine congrArg _ (setLIntegral_congr_fun measurableSet_Ioi fun t ht => congrArg₂ _ ?_ rfl)
    refine measure_congr ?_
    filter_upwards [hfin] with y hy
    exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hy).symm
  · -- `u = ∞` on a set of positive measure: both sides are `∞`.
    have hL : ∫⁻ y, u y ^ p ∂ν = ∞ := by
      have hlevel : {y | u y ^ p = ∞} = {y | u y = ∞} :=
        Set.ext fun y => ENNReal.rpow_eq_top_iff_of_pos hp
      refine lintegral_eq_top_of_measure_eq_top_ne_zero (hu.pow_const p) ?_
      rwa [hlevel]
    have hR : ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} *
        ENNReal.ofReal (t ^ (p - 1)) = ∞ := by
      have hsub : ∀ {t : ℝ}, {y | u y = ∞} ⊆ {y | ENNReal.ofReal t < u y} := by
        intro t y (hy : u y = ∞)
        rw [Set.mem_ofPred_eq, hy]
        exact ENNReal.ofReal_lt_top
      refine top_le_iff.1 ?_
      calc (∞ : ℝ≥0∞)
          = ν {y | u y = ∞} * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) := by
            rw [lintegral_ofReal_rpow_Ioi (p - 1), ENNReal.mul_top hnull]
        _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | u y = ∞} * ENNReal.ofReal (t ^ (p - 1)) :=
            (lintegral_const_mul _ (by fun_prop)).symm
        _ ≤ _ := lintegral_mono fun t => mul_le_mul_left (measure_mono hsub) _
    rw [hL, hR, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne']

/-! ### A `C¹` primitive of a truncated power -/

end TauCeti
