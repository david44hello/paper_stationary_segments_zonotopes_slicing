-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Defs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Chord

variable {h : ℕ}

def base (K : Set (Vec (h+1))) : Set (Vec h) := (fun x => x ∘ Fin.succ) '' K

def vertical (h : ℕ) : Vec (h+1) := Pi.single 0 1

def band (Q : Set (Vec h)) (m r : Vec h → ℝ) : Set (Vec (h+1)) :=
  {x | (x ∘ Fin.succ) ∈ Q ∧ x 0 ∈ Icc (m (x ∘ Fin.succ) - r (x ∘ Fin.succ))
    (m (x ∘ Fin.succ) + r (x ∘ Fin.succ))}

/-- Geometry and regularity of vertical chord endpoints. -/
structure Data (Q : Set (Vec h)) (m r : Vec h → ℝ) (b : ℝ) : Prop where
  body : Body Q
  width : ∀ x ∈ Q, b ≤ r x
  plus : ConcaveOn ℝ Q (fun x => r x + m x)
  minus : ConcaveOn ℝ Q (fun x => r x - m x)
  even : ∀ x ∈ Q, r (-x) = r x
  odd : ∀ x ∈ Q, m (-x) = -m x
  measurable_m : Measurable m
  measurable_r : Measurable r
  bounded : ∃ C : ℝ, ∀ x ∈ Q, |m x| ≤ C ∧ |r x| ≤ C

end Chord

end Segments
