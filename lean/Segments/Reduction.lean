-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Slide
public import Segments.Zonotope
public import Segments.Vertical

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

/-- Theorem 1.1 from the stationary comparison of Theorem 1.2. -/
theorem zonotope_of_comparison (hs : StationaryComparison) : SharpZonotope :=
  sharpZonotope_of_stationaryComparison hs (fun a ha hm => Slide.planar_base a ha hm)

/-- Reduction to the strict comparison for isotropic bodies oriented vertically. -/
theorem both_of_vertical (h : Chord.VerticalStrict) :
    StationaryComparison ∧ SharpZonotope := by
  have hs : StationaryComparison := Chord.stationaryComparison_of_verticalStrict h
  exact ⟨hs, zonotope_of_comparison hs⟩

end Segments
