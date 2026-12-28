-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D10.Block1
public import Segments.Replay.D10.Block2
public import Segments.Replay.D10.Block3
public import Segments.Replay.D10.Block4
public import Segments.Replay.D10.Block5
public import Segments.Replay.D10.Block6
public import Segments.Replay.D10.Block7
public import Segments.Replay.D10.Block8
public import Segments.Replay.D10.Block9
public import Segments.Replay.D10.Block10

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D10 in
theorem verified10 : verified 9 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine part1 (combine
    (combine (combine (combine part2 (combine part3 (combine (combine (combine (combine (combine part4
    part5) part6) (combine part7 (combine (combine (combine part8 (combine part9 part10)) part11) (combine
    (combine (combine part12 part13) part14) part15)))) part16) (combine (combine (combine part17 (combine
    (combine part18 (combine part19 (combine part20 part21))) (combine part22 (combine (combine part23
    part24) part25)))) part26) (combine part27 (combine (combine (combine (combine part28 part29) part30)
    (combine (combine part31 part32) part33)) part34)))))) part35) (combine (combine (combine part36
    (combine (combine part37 (combine (combine (combine (combine part38 part39) part40) part41) (combine
    part42 (combine part43 part44)))) (combine part45 (combine (combine part46 part47) part48)))) part49)
    (combine (combine (combine part50 (combine (combine part51 (combine part52 part53)) part54)) part55)
    (combine (combine (combine (combine (combine part56 part57) part58) part59) (combine part60 (combine
    part61 part62))) part63)))) part64)) part65) (combine (combine (combine (combine (combine part66
    (combine (combine part67 (combine part68 part69)) part70)) part71) (combine part72 (combine part73
    part74))) part75) part76)) part77) part78) part79) part80) part81) part82)

end Segments.Subdivision
