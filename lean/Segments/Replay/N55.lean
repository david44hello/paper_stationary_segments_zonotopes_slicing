-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Subdivision

/- Exact cap and scale subdivision for ambient dimension 55. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 24000 in
theorem verified55 : verified 54 = true := by
  unfold verified
  rw [← quick_eq]
  decide +kernel

end Subdivision
end Segments
