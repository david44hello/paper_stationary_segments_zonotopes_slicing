-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D18.Block1
public import Segments.Replay.D18.Block2
public import Segments.Replay.D18.Block3
public import Segments.Replay.D18.Block4
public import Segments.Replay.D18.Block5

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D18 in
theorem verified18 : verified 17 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine
    part1 (combine (combine part2 (combine (combine part3 (combine part4 (combine part5 part6))) part7))
    part8)) part9) (combine (combine (combine (combine (combine (combine (combine part10 (combine part11
    part12)) part13) (combine part14 (combine (combine part15 part16) part17))) (combine part18 (combine
    part19 part20))) part21) (combine part22 (combine part23 part24))) part25)) part26) part27) part28)
    part29) part30) part31) part32) part33)

end Segments.Subdivision
