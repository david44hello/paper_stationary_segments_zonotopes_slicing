-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourShort
public import Segments.FourFast

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false

namespace Four
open Subdivision

def fastGate (p : Rect) : Bool :=
  decide (p.b-p.a ≤ 1/32 ∧ p.m-p.l ≤ 1/8) && Fast.Q.lt (FourFast.tu p) 1

theorem fastGate_eq (p : Rect) : fastGate p = eligible p := by
  rw [Bool.eq_iff_iff]
  simp [fastGate,eligible]

theorem tree_of_quick {n : ℕ} {p : Rect} (s : Guide)
    (hs : replay Fast.basic fastGate pl FourFast.peakTestAt n p s = true) :
    tree pass direction n p = true := by
  exact replay_sound pass_of_primary (fun q he => pass_of_peak ((fastGate_eq q) ▸ he))
    (fun _ _ _ _ => FourFast.peakTestAt_sound) s hs

end Four

end Segments
