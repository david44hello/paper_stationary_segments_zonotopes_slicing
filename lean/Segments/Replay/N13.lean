-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D13.Block1
public import Segments.Replay.D13.Block2
public import Segments.Replay.D13.Block3
public import Segments.Replay.D13.Block4
public import Segments.Replay.D13.Block5
public import Segments.Replay.D13.Block6
public import Segments.Replay.D13.Block7
public import Segments.Replay.D13.Block8
public import Segments.Replay.D13.Block9
public import Segments.Replay.D13.Block10
public import Segments.Replay.D13.Block11
public import Segments.Replay.D13.Block12
public import Segments.Replay.D13.Block13
public import Segments.Replay.D13.Block14

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D13 in
theorem verified13 : verified 12 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine part1 (combine
    (combine (combine (combine (combine (combine (combine part2 (combine (combine part3 (combine part4
    (combine (combine part5 part6) part7))) (combine part8 (combine (combine (combine part9 part10) part11)
    (combine part12 (combine (combine (combine part13 part14) part15) (combine part16 part17)))))))
    (combine part18 (combine (combine part19 (combine (combine part20 (combine (combine part21 part22)
    part23)) part24)) part25))) (combine part26 (combine (combine (combine (combine part27 (combine
    (combine part28 part29) part30)) part31) (combine (combine (combine (combine part32 part33) part34)
    (combine part35 part36)) part37)) part38))) (combine part39 (combine (combine (combine (combine
    (combine (combine part40 (combine part41 part42)) part43) part44) (combine part45 (combine (combine
    part46 part47) part48))) part49) (combine (combine part50 part51) (combine part52 (combine (combine
    part53 part54) part55)))))) part56) (combine (combine (combine part57 (combine (combine part58 (combine
    (combine part59 part60) part61)) part62)) part63) (combine (combine (combine part64 (combine (combine
    part65 part66) part67)) part68) (combine (combine (combine part69 part70) part71) part72)))) part73))
    part74) (combine (combine (combine (combine (combine part75 (combine (combine part76 part77) part78))
    part79) (combine part80 part81)) part82) part83)) part84) part85) part86) part87) part88) part89)

end Segments.Subdivision
