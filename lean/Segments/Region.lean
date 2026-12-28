-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FromReplay

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Chord

/-- Apply the normalized product test in one specified dimension. -/
theorem comparison_of_product {h : ℕ} (test : ProductAt h)
    (V : Set (Vec (h+1))) (e : Vec (h+1)) (b : ℝ)
    (hc : IsCompact V) (hv : Convex ℝ V) (hs : ∀ x, x ∈ V ↔ -x ∈ V)
    (he : normSq e = 1) (hb : 0 < b) (hi : (interior (addSegment V e b)).Nonempty)
    (hd : HasDerivAt (fun z => iso (addSegment V e z)) 0 b)
    (hm : volume.real V ≤ 6/((h:ℝ)+7) * volume.real (addSegment V e b))
    (B : Matrix (Fin h) (Fin (h+1)) ℝ) (hB : Projection e B) :
    let K := addSegment V e b
    let Q := B.mulVec '' K
    (Prism K e → iso K = iso Q) ∧ (¬ Prism K e → iso K < iso Q) :=
  ⟨fun hpr => Zono.iso_prism hpr hB,
   strict_of_vertical_at (vertical_of_product_at test) V e b hc hv hs he hb hi hd hm B hB⟩

/-- The stationary theorem follows once the exact rational tests in dimensions
5 through 59 and the two exceptional dimensions are established. -/
theorem comparison_of_replay (hp : Published.VarianceBound)
    (three : ProductAt 2) (four : ProductAt 3)
    (tests : ∀ h, 4 ≤ h → h ≤ 58 → Subdivision.verified h = true) : StationaryComparison := by
  apply comparison_of_finite hp
  intro h hh hl
  by_cases low : h ≤ 3
  · interval_cases h
    · exact three
    · exact four
  exact Primary.verified_product hp hh hl (tests h (by omega) hl)

end Chord

/-- The same rational tests and the same two exceptional dimensions suffice for
the zonotope theorem, with its equality cases. -/
theorem zonotope_of_replay (hp : Published.VarianceBound)
    (three : Chord.ProductAt 2) (four : Chord.ProductAt 3)
    (tests : ∀ h, 4 ≤ h → h ≤ 58 → Subdivision.verified h = true) : SharpZonotope :=
  zonotope_of_comparison (Chord.comparison_of_replay hp three four tests)

end Segments
