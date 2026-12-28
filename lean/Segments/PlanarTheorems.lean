-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Planar
public import Segments.Certificate

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

/-- Theorem 1.4. For the uniform law on an origin-symmetric planar convex body
with identity covariance, the mixed moment in any unit direction is at most 14/5,
with equality precisely for squares. -/
theorem theorem_1_4 : PlanarMixed := planar_mixed_of_polar polar_nonnegative

/-- Theorem 1.3. For the uniform law on an origin-symmetric planar convex body
with identity covariance, the variance bound holds for every symmetric matrix.
For a nonzero matrix equality characterizes squares with the stated alignment. -/
theorem theorem_1_3 : PlanarVariance := planar_variance theorem_1_4 marginal

/-- Theorem 1.3. For the uniform law on an origin-symmetric planar convex body
with identity covariance, the squared norm has variance at most 8/5, with equality
precisely for squares. -/
theorem radial_variance (K : Set Plane) (hK : Body K) (hi : cov K = 1) :
    variance K normSq ≤ 8/5 ∧ (variance K normSq = 8/5 ↔ Square K) :=
  PlanarVariance.radial theorem_1_4 K hK hi

end Segments
