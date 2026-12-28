-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.ThreeBridge
public import Segments.Four
public import Segments.Region
public import Segments.PlanarTheorems
public import Segments.Replay.N3
public import Segments.Replay.N4
public import Segments.Replay.N5
public import Segments.Replay.N6
public import Segments.Replay.N7
public import Segments.Replay.N8
public import Segments.Replay.N9
public import Segments.Replay.N10
public import Segments.Replay.N11
public import Segments.Replay.N12
public import Segments.Replay.N13
public import Segments.Replay.N14
public import Segments.Replay.N15
public import Segments.Replay.N16
public import Segments.Replay.N17
public import Segments.Replay.N18
public import Segments.Replay.N19
public import Segments.Replay.N20
public import Segments.Replay.N21
public import Segments.Replay.N22
public import Segments.Replay.N23
public import Segments.Replay.N24
public import Segments.Replay.N25
public import Segments.Replay.N26
public import Segments.Replay.N27
public import Segments.Replay.N28
public import Segments.Replay.N29
public import Segments.Replay.N30
public import Segments.Replay.N31
public import Segments.Replay.N32
public import Segments.Replay.N33
public import Segments.Replay.N34
public import Segments.Replay.N35
public import Segments.Replay.N36
public import Segments.Replay.N37
public import Segments.Replay.N38
public import Segments.Replay.N39
public import Segments.Replay.N40
public import Segments.Replay.N41
public import Segments.Replay.N42
public import Segments.Replay.N43
public import Segments.Replay.N44
public import Segments.Replay.N45
public import Segments.Replay.N46
public import Segments.Replay.N47
public import Segments.Replay.N48
public import Segments.Replay.N49
public import Segments.Replay.N50
public import Segments.Replay.N51
public import Segments.Replay.N52
public import Segments.Replay.N53
public import Segments.Replay.N54
public import Segments.Replay.N55
public import Segments.Replay.N56
public import Segments.Replay.N57
public import Segments.Replay.N58
public import Segments.Replay.N59

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false

/-- The integer argument is the dimension of the projection. -/
theorem primary_tests (h : ℕ) (hl : 4 ≤ h) (hu : h ≤ 58) :
    Subdivision.verified h = true := by
  interval_cases h
  · exact Subdivision.verified5
  · exact Subdivision.verified6
  · exact Subdivision.verified7
  · exact Subdivision.verified8
  · exact Subdivision.verified9
  · exact Subdivision.verified10
  · exact Subdivision.verified11
  · exact Subdivision.verified12
  · exact Subdivision.verified13
  · exact Subdivision.verified14
  · exact Subdivision.verified15
  · exact Subdivision.verified16
  · exact Subdivision.verified17
  · exact Subdivision.verified18
  · exact Subdivision.verified19
  · exact Subdivision.verified20
  · exact Subdivision.verified21
  · exact Subdivision.verified22
  · exact Subdivision.verified23
  · exact Subdivision.verified24
  · exact Subdivision.verified25
  · exact Subdivision.verified26
  · exact Subdivision.verified27
  · exact Subdivision.verified28
  · exact Subdivision.verified29
  · exact Subdivision.verified30
  · exact Subdivision.verified31
  · exact Subdivision.verified32
  · exact Subdivision.verified33
  · exact Subdivision.verified34
  · exact Subdivision.verified35
  · exact Subdivision.verified36
  · exact Subdivision.verified37
  · exact Subdivision.verified38
  · exact Subdivision.verified39
  · exact Subdivision.verified40
  · exact Subdivision.verified41
  · exact Subdivision.verified42
  · exact Subdivision.verified43
  · exact Subdivision.verified44
  · exact Subdivision.verified45
  · exact Subdivision.verified46
  · exact Subdivision.verified47
  · exact Subdivision.verified48
  · exact Subdivision.verified49
  · exact Subdivision.verified50
  · exact Subdivision.verified51
  · exact Subdivision.verified52
  · exact Subdivision.verified53
  · exact Subdivision.verified54
  · exact Subdivision.verified55
  · exact Subdivision.verified56
  · exact Subdivision.verified57
  · exact Subdivision.verified58
  · exact Subdivision.verified59

/-- Theorem 1.2. Assume Published.VarianceBound. In dimension n ≥ 3 add a centered segment in a unit direction to an origin-symmetric compact convex set V.
Assume the sum K has interior, its normalized determinant is stationary at positive half-length b, and V has at most 6/(n + 6) of the volume of K.
Then orthogonal projection along the segment preserves the determinant for prisms along that direction and strictly increases it otherwise. -/
theorem theorem_1_2 (hp : Published.VarianceBound) : StationaryComparison :=
  Chord.comparison_of_replay hp (Three.product_of_tree hp Subdivision.verified3)
    (Four.product_of_tree hp Subdivision.verified4) primary_tests

/-- Theorem 1.1. Assume Published.VarianceBound. In dimension n ≥ 1 take at
most n + 6 vectors spanning the space. The origin-centered zonotope generated
by them satisfies the cube bound, with equality precisely for parallelepipeds. -/
theorem theorem_1_1 (hp : Published.VarianceBound) : SharpZonotope :=
  zonotope_of_comparison (theorem_1_2 hp)

end Segments
