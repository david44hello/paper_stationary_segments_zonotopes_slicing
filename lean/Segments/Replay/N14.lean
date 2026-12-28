-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D14.Block1
public import Segments.Replay.D14.Block2
public import Segments.Replay.D14.Block3
public import Segments.Replay.D14.Block4
public import Segments.Replay.D14.Block5
public import Segments.Replay.D14.Block6
public import Segments.Replay.D14.Block7
public import Segments.Replay.D14.Block8
public import Segments.Replay.D14.Block9
public import Segments.Replay.D14.Block10
public import Segments.Replay.D14.Block11
public import Segments.Replay.D14.Block12

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D14 in
theorem verified14 : verified 13 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine
    part1 (combine (combine part2 (combine (combine part3 (combine part4 (combine part5 (combine part6
    part7)))) part8)) part9)) part10) (combine (combine (combine (combine (combine (combine (combine part11
    (combine (combine part12 (combine (combine (combine part13 part14) part15) (combine (combine part16
    part17) part18))) (combine part19 (combine (combine part20 (combine part21 part22)) (combine part23
    (combine part24 part25)))))) (combine part26 (combine part27 part28))) (combine part29 (combine
    (combine (combine (combine part30 part31) part32) (combine (combine (combine part33 part34) (combine
    part35 part36)) part37)) part38))) (combine part39 (combine (combine (combine (combine (combine part40
    part41) part42) (combine part43 (combine part44 part45))) part46) (combine part47 (combine part48
    (combine part49 part50)))))) part51) (combine (combine (combine part52 (combine (combine part53
    (combine part54 part55)) part56)) part57) (combine (combine (combine part58 (combine (combine part59
    part60) part61)) part62) (combine (combine part63 part64) part65)))) part66)) part67) (combine (combine
    (combine part68 (combine part69 part70)) part71) part72)) part73) part74) part75) part76) part77)
    part78)

end Segments.Subdivision
