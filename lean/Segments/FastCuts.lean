-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCap
public import Segments.Cuts

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false

namespace Subdivision

def quick (h : ℕ) (p : Rect) := Fast.primary h p.a p.b p.l p.m

theorem quick_eq (h : ℕ) : quick h = primary h := by
  funext p
  exact Fast.primary_eq_decide h p.a p.b p.l p.m

theorem tree_of_quick {h k : ℕ} {p : Rect} (s : Plan)
    (hs : confirm (quick h) direction k p s = true) :
    tree (primary h) direction k p = true := by
  rw [quick_eq] at hs
  exact tree_of_confirm s hs

end Subdivision

end Segments
