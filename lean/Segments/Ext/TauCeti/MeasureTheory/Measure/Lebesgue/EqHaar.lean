/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Haar measure under dilations and affine maps

The dimension root of outer volume scales by the absolute value of a real dilation
in a positive-dimensional real inner product space. The identity applies to arbitrary
sets and infinite outer volumes, and supplies the scaling law for volume inequalities.

An affine map of a finite-dimensional real normed space multiplies every additive Haar measure
by the absolute value of the determinant of its linear part
(`MeasureTheory.Measure.addHaar_image_affineMap`, and
`MeasureTheory.Measure.addHaar_image_affineEquiv` for affine equivalences), the affine form of
Mathlib's `MeasureTheory.Measure.addHaar_image_linearMap`. Hence the absolute value of that
determinant is the ratio of the measure of a set to the measure of its preimage, when the latter
is positive and finite
(`MeasureTheory.Measure.abs_det_linear_eq_measureReal_div_measureReal_preimage`). The affine
dilation `y ↦ x + r • y`, `r ≠ 0`, is quasi-measure-preserving for every additive Haar
measure (`MeasureTheory.Measure.quasiMeasurePreserving_add_smul`, and
`MeasureTheory.Measure.quasiMeasurePreserving_sub_smul` for `y ↦ x - r • y`), and it scales
measures by the
inverse dimension power of `|r|` (`MeasureTheory.Measure.addHaar_preimage_add_smul`,
`MeasureTheory.Measure.ofReal_abs_pow_mul_addHaar_preimage_add_smul`), in particular the measure
of the part of a set in a ball or closed ball
(`MeasureTheory.Measure.addHaar_preimage_add_smul_inter_ball'`,
`MeasureTheory.Measure.addHaar_preimage_add_smul_inter_ball`,
`MeasureTheory.Measure.addHaar_preimage_add_smul_inter_closedBall`) and the corresponding
equivalences for rescaling lower volume bounds
(`MeasureTheory.Measure.le_mul_addHaar_preimage_add_smul_iff`,
`MeasureTheory.Measure.le_mul_addHaar_preimage_add_smul_inter_ball_iff`).

`MeasureTheory.Measure.addHaar_preimage_comp_sub_right_ball` gives the corresponding
translation-and-scaling formula for preimages of balls under linear maps.

A linear map into a finite-dimensional real normed space that is not surjective has almost every
fibre empty for every additive Haar measure on the codomain
(`LinearMap.ae_preimage_singleton_eq_empty`), since its range is a strict subspace.

For an invertible real square matrix `A` and nonnegative bounds `a i`, the region
`{x | ∀ i, |(A *ᵥ x) i| ≤ a i}` cut out by the linear forms of `A` has volume
`2 ^ n * (∏ i, a i) / |det A|`, where `n` is the size of `A`
(`Matrix.volume_setOf_forall_abs_mulVec_le`). It is the preimage of a coordinate box under `A`;
this is the volume computation behind Minkowski's linear forms theorem. An orthogonal real matrix
preserves Lebesgue measure (`Matrix.measurePreserving_mulVecLin_of_mem_orthogonalGroup`).

An invertible complex matrix `u` rescales additive Haar measure on `ι → ℂ` by `‖u.det‖⁻²`
under pushforward (`TauCeti.map_mulVec_addHaar_eq_smul`). The corresponding change of
variables for nonnegative integrals is `TauCeti.lintegral_eq_norm_det_sq_mul_lintegral_mulVec`.
These formulas adapt the change of variables in grh-lean,
`src/Lib/General/Analysis/GaussianIntegral.lean`.

An additive Haar measure on an `n`-dimensional real normed space has the power bound
`μ (closedBall x r) ≤ μ (ball 0 1) * r ^ n` on closed balls of every radius
(`MeasureTheory.Measure.addHaar_closedBall_le_mul_rpow`), in the form taken by the results on
measures with a power bound on closed balls in `TauCeti.MeasureTheory.Measure.PowerBound`. In
particular the closure of a set has additive Haar measure at most the measure of the unit ball
times the dimension power of its diameter
(`MeasureTheory.Measure.addHaar_closure_le_mul_ediam_pow`).

In a nontrivial finite-dimensional real normed space, the additive Haar measure of the ball of
radius `r` about any point tends to `∞` as `r → ∞`
(`MeasureTheory.Measure.tendsto_addHaar_ball_atTop`).

An element of finite order acting linearly on a finite-dimensional real space preserves every
additive Haar measure, because its determinant has finite order and so absolute value one
(`MeasureTheory.Measure.addHaar_preimage_smul_of_isOfFinOrder`). Hence a finite group acting
linearly preserves every additive Haar measure
(`MeasureTheory.Measure.smulInvariantMeasure_addHaar`).

For a continuous linear form `ψ` and `t ≥ 0`, the vectors `v` with `|ψ v| ≤ t ‖v‖` form a closed
cone about the kernel of `ψ`. Its part in the closed ball of radius `R > 0` has measure
`R ^ dim E` times that of its part in the closed unit ball
(`MeasureTheory.Measure.addHaar_closedBall_inter_setOf_abs_le_mul_norm`). For `ψ ≠ 0` the kernel
is a proper subspace, hence null, and the latter measure tends to zero as `t → 0⁺`
(`MeasureTheory.Measure.tendsto_addHaar_closedBall_inter_setOf_abs_le_mul_norm`).
-/

public section

open _root_.MeasureTheory Metric Set
open scoped ENNReal Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Dimension-root volume scales linearly under every real dilation, including zero.
This identity holds for arbitrary sets and infinite outer volumes. -/
theorem volume_smul_rpow {A : Set E} (hn : Module.finrank ℝ E ≠ 0) (c : ℝ) :
    volume (c • A) ^ ((Module.finrank ℝ E : ℝ)⁻¹) =
      ENNReal.ofReal |c| * volume A ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  rw [Measure.addHaar_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    abs_pow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg c) hn]

end TauCeti


