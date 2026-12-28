-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D20.Block1
public import Segments.Replay.D20.Block2
public import Segments.Replay.D20.Block3

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D20 in
theorem verified20 : verified 19 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine
    part1 (combine (combine part2 (combine (combine part3 (combine part4 (combine part5 part6))) part7))
    part8)) part9) (combine (combine (combine (combine (combine part10 part11) part12) part13) part14)
    part15)) part16) part17) part18) part19) part20) part21) part22) part23)

end Segments.Subdivision
