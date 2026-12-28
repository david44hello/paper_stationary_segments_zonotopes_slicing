-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D27.Block1

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D27 in
theorem verified27 : verified 26 = true := by
  unfold verified
  exact
    (combine (combine part1 part2) part3)

end Segments.Subdivision
