-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

theorem slide_strict {a b c d e f t : ℝ} (h : d^2 < a*f) (ht : 0 < t) :
    let D := fun s : ℝ => a * (c + 2*s*e + s^2*f) - (b+s*d)^2
    D 0 < D t ∨ D 0 < D (-t) := by
  dsimp only
  by_contra hn
  push Not at hn
  have ht2 : 0 < t ^ 2 := by positivity
  have hpos : 0 < (a * f - d ^ 2) * t ^ 2 :=
    mul_pos (sub_pos.mpr h) ht2
  nlinarith only [hn.1, hn.2, hpos]

end Segments
