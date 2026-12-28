# Reading the Lean formalization

Theorem numbers follow version 2. The [claim map](CLAIM_MAP.tsv) gives the five statements compared, including the radial specialization of Theorem 1.3. All declarations below are in the namespace `Segments`.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The objects

In `Defs.lean` a point is a function from `Fin n` to the reals. The dot product supplies the squared Euclidean norm. Symmetry about zero makes the matrix of second moments the covariance. For full-dimensional origin-symmetric convex bodies, `iso` is the normalized covariance determinant of Section 1. In dimension d this is 12ᵈ times the covariance determinant divided by squared d-volume. The dimension drops by one on projection. Equivalently this quantity is (√12 L)²ᵈ, where L is the isotropic constant. Thus for d ≥ 1 a bound of one is equivalent to L ≤ 1/√12, with the same equality case.

For a unit vector e, `Projection e B` uses orthonormal rows annihilating e. They identify the orthogonal complement with ordinary coordinate space of dimension one less. `Prism K e` uses a transverse central hyperplane given by a linear functional taking the value one at e. The hyperplane may be oblique. The hypotheses on the body with the segment added supply full dimension, even if deleting the segment leaves zero volume.

## From stationary segments to zonotopes

`Results.lean` gives `theorem_1_1` from `theorem_1_2` via `zonotope_of_comparison`. For n ≥ 1 the zonotope is a sum of at most n + 6 origin-centered segments in dimension n. The spanning hypothesis permits repeated and zero generators. For each fixed list length that permits a spanning family, `Zono.attain` in `ZonotopeAttain.lean` proves existence of a maximizing spanning list by compactness of the normalized matrices. In `Zonotope.lean` the proof then uses deletion volumes to select a nonzero column. The stationary comparison and the projection formula reduce the dimension. The planar part of the induction uses the opposite-vertex slide. The equality argument treats oblique prisms as well as Cartesian products.

## Why projection increases the normalized determinant

`Vertical.lean` changes coordinates. `Stationarity.lean` differentiates volume and determinant at the given positive half-length. `GeometryPrism.lean` deals with constant chord width. The normalized chord problem `Chord.ProductAt` is defined in `Comparison.lean`. For nonprisms under these normalized chord hypotheses the squared mean chord half-width, divided by three and multiplied by the determinant of the projected covariance, exceeds one.

The sole mathematical input beyond the paper's hypotheses is `Published.VarianceBound` in `Inputs/Published.lean`. This is the 5.49 inequality in [Goel, Theorem 1.1, version 2](https://doi.org/10.5281/zenodo.25677927). It applies to even upper semicontinuous isotropic log-concave probability densities. `Gamma.lean` and the two variance arguments in `Forward.lean` and `Reverse.lean` connect it to the body and the whitened projection.

* For dimension at least 60, `ThirdMoment.lean` uses a strengthened third-moment estimate. If X is relative chord width minus one, δ is the allowed deletion fraction and z is the mean of X², the product (X + δ)(X − z/δ)² is nonnegative. Integration bounds the mean of X³ from below by z²/δ − δz.
* From 5 through 59, the cap comparison controls short chords. `Radial.lean` and `PairCost.lean` handle pairing along rays. `Box.lean` and `FromReplay.lean` turn rational bounds on a rectangle into the strict comparison. `Region.lean` combines the dimensions.
* In dimension three, `ThreeBridge.lean` uses the planar variance loss in `PlanarLoss.lean` and the two midpoint inequalities in `ThreePair.lean`. The same matched cap and base covariance enter all five tests.
* In dimension four, `Four.lean` combines the direct determinant test, the trace inequality, the directional bound in `Axis.lean` and the supporting plane argument in `FourPlane.lean`. `FourCover.lean` requires both closed halves at every peak bisection.

## Exact arithmetic

In `Subdivision.lean` the parameter h counts coordinates of the projection. In `Replay/N5.lean`, for example, the dimension of the original body is five and h is four. The rational inequalities are proved sufficient on entire closed rectangles. The split patterns in `Replay` tell the kernel which tests to try. Both children must pass. `FastCuts.lean` proves that the accelerated arithmetic gives the same primary test. `FourGuide.lean` and `FourQuick.lean` verify the additional split patterns and test choices in dimension four. A suggested test succeeds only when its computed inequalities hold. No separate program supplies a theorem hypothesis.

## Planar moments

`PlanarTheorems.lean` gives the unconditional planar statements. `Marginal.lean` proves support and fourth-moment bounds with rigidity. `Variance.lean` treats both possible sign patterns of the eigenvalues. `Graph.lean`, `Invariant.lean`, `Tents.lean` and `Polar.lean` reduce the mixed moment to a symmetric integral over five parameters. `Variation.lean` handles the first variation.

The degree-17 sign certificate uses a different expansion from Appendix A.3. It subtracts an explicitly nonnegative expression in `Correction.lean`. The remaining integer coefficients are nonnegative. `Certificate.lean` combines the bounds for the original expansion in `Bound.lean` and `Expansion.lean` with those for the correction in `CorrectionBound.lean`. The resulting remainder is homogeneous of degree 17 and every coefficient has absolute value below 2¹²⁰/4. `PackedCode.lean` proves that distinct degree-17 monomials have distinct digit positions. `Packed.lean` controls carries, and `Signs.lean` checks the integer identity by kernel reduction. `Certificate.lean` applies this to the integral identity in `Polynomial.lean`.

## Verification checks

`lake comparator` matched the five proved declarations to the specifications in `RegistryChallenge.lean`. All seven checker runs passed across five distinct kernel implementations on the same unsplit Comparator solution export.

| Kernel implementation | How the proof was checked |
| --- | --- |
| Lean 4.37.1 | Comparator ran the default kernel. A second run used `leanchecker-paranoid --from-export`. |
| lean4lean | A single serial run of `lean4lean --import` checked the entire export. |
| con-ron | Accepted all 77,949 declarations in verified mode. |
| con-leche | Accepted all 77,949 declarations in verified mode. |
| nanoda | Both `nanoda_bin` 0.4.31 bundled with Lean 4.37.1 and standalone 0.4.32 checked the export. |

The standalone nanoda run peaked at 19.38 GiB, above the 14 GB budget for the hosted preflight. We skipped that preflight and verified the build on a workstation with a hard 28 GB memory limit. The 16-thread build from scratch passed without using swap. Peak memory was 20.41 GiB for the whole control group. Anonymous memory peaked at 17.95 GiB.
