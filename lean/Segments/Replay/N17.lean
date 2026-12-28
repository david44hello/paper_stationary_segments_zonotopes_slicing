-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D17.Block1
public import Segments.Replay.D17.Block2
public import Segments.Replay.D17.Block3
public import Segments.Replay.D17.Block4
public import Segments.Replay.D17.Block5
public import Segments.Replay.D17.Block6

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D17 in
theorem verified17 : verified 16 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine
    part1 (combine (combine part2 (combine (combine part3 (combine part4 (combine (combine (combine part5
    part6) part7) (combine part8 part9)))) part10)) part11)) part12) (combine (combine (combine (combine
    (combine (combine (combine part13 (combine (combine part14 (combine part15 part16)) part17)) part18)
    (combine part19 (combine (combine part20 part21) part22))) (combine part23 (combine (combine (combine
    part24 part25) part26) part27))) part28) (combine part29 (combine part30 part31))) part32)) part33)
    (combine (combine part34 part35) part36)) part37) part38) part39) part40) part41) part42)

end Segments.Subdivision
