-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D25.Block1

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D25 in
theorem verified25 : verified 24 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine part1 (combine
    (combine part2 part3) part4)) part5) part6) part7) part8) part9) part10) part11) part12)

end Segments.Subdivision
