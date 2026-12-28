-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Correction

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace TentPoly

set_option maxHeartbeats 30000000 in
theorem signs : certified 120 := by
  unfold certified
  decide +kernel

end TentPoly
end Segments
