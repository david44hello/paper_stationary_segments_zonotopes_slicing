-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Published

/-- Theorem 1.1 of Goel, *The sharp slicing conjecture for symmetric convex bodies
and its entropy form stand or fall together, equality cases included*, version 2,
doi:10.5281/zenodo.25677927. Here f denotes the upper semicontinuous representative.
Evenness makes the second moments the covariance entries. -/
def VarianceBound : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ f : Vec n → ℝ,
    (∀ x, 0 ≤ f x) → UpperSemicontinuous f → (∀ x, f (-x) = f x) →
    ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)) →
    (∫ x, f x) = 1 →
    (∀ i j, (∫ x, x i * x j * f x) = if i = j then (1 : ℝ) else 0) →
    ∀ N : Mat n, N.IsSymm →
    (∫ x, (quad N x - ∫ y, quad N y * f y)^2 * f x) ≤ (549/100) * (N*N).trace

end Published

end Segments
