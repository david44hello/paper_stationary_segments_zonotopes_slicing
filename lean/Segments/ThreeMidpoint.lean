-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Three
public import Segments.ThreePair

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Three

theorem midpoint_estimates : MidpointInput := by
  intro Q m r b c A H
  have h := ThreePair.midpoints A.hd A.hb A.body A.iso A.lower H
  exact ⟨h.1, h.2⟩

end Three
end Segments
