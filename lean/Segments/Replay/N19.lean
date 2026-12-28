-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D19.Block1
public import Segments.Replay.D19.Block2
public import Segments.Replay.D19.Block3
public import Segments.Replay.D19.Block4

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D19 in
theorem verified19 : verified 18 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine
    part1 (combine (combine part2 (combine (combine part3 (combine part4 (combine part5 part6))) part7))
    part8)) part9) (combine (combine (combine (combine (combine part10 part11) (combine part12 (combine
    part13 part14))) part15) (combine part16 (combine part17 part18))) part19)) part20) part21) part22)
    part23) part24) part25) part26) part27)

end Segments.Subdivision
