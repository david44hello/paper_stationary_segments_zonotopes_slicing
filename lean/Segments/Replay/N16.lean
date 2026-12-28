-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D16.Block1
public import Segments.Replay.D16.Block2
public import Segments.Replay.D16.Block3
public import Segments.Replay.D16.Block4
public import Segments.Replay.D16.Block5
public import Segments.Replay.D16.Block6
public import Segments.Replay.D16.Block7
public import Segments.Replay.D16.Block8

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D16 in
theorem verified16 : verified 15 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine
    part1 (combine (combine part2 (combine (combine part3 (combine part4 (combine part5 (combine part6
    part7)))) part8)) part9)) part10) (combine (combine (combine (combine (combine (combine (combine part11
    (combine (combine part12 (combine part13 part14)) (combine part15 (combine part16 part17)))) part18)
    (combine part19 (combine (combine (combine (combine part20 part21) part22) part23) part24))) (combine
    part25 (combine (combine (combine part26 part27) part28) (combine part29 part30)))) part31) (combine
    part32 (combine part33 part34))) part35)) part36) (combine (combine (combine part37 part38) part39)
    part40)) part41) part42) part43) part44) part45) part46)

end Segments.Subdivision
