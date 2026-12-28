-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D15.Block1
public import Segments.Replay.D15.Block2
public import Segments.Replay.D15.Block3
public import Segments.Replay.D15.Block4
public import Segments.Replay.D15.Block5
public import Segments.Replay.D15.Block6
public import Segments.Replay.D15.Block7
public import Segments.Replay.D15.Block8
public import Segments.Replay.D15.Block9

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D15 in
theorem verified15 : verified 14 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine
    part1 (combine (combine part2 (combine (combine part3 (combine part4 (combine part5 (combine (combine
    (combine part6 (combine part7 part8)) part9) part10)))) part11)) part12)) part13) (combine (combine
    (combine (combine (combine (combine (combine part14 (combine (combine part15 (combine (combine (combine
    part16 part17) part18) (combine (combine part19 part20) part21))) (combine part22 (combine part23
    part24)))) part25) (combine part26 (combine (combine (combine (combine part27 part28) part29) (combine
    (combine part30 part31) part32)) part33))) (combine part34 (combine (combine (combine part35 part36)
    part37) (combine part38 (combine part39 part40))))) part41) (combine part42 (combine (combine (combine
    part43 part44) part45) (combine part46 part47)))) part48)) part49) (combine (combine (combine part50
    part51) part52) part53)) part54) part55) part56) part57) part58) part59)

end Segments.Subdivision
