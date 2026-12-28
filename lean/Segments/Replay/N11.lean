-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D11.Block1
public import Segments.Replay.D11.Block2
public import Segments.Replay.D11.Block3
public import Segments.Replay.D11.Block4
public import Segments.Replay.D11.Block5
public import Segments.Replay.D11.Block6
public import Segments.Replay.D11.Block7
public import Segments.Replay.D11.Block8
public import Segments.Replay.D11.Block9
public import Segments.Replay.D11.Block10
public import Segments.Replay.D11.Block11
public import Segments.Replay.D11.Block12
public import Segments.Replay.D11.Block13
public import Segments.Replay.D11.Block14
public import Segments.Replay.D11.Block15
public import Segments.Replay.D11.Block16
public import Segments.Replay.D11.Block17
public import Segments.Replay.D11.Block18
public import Segments.Replay.D11.Block19
public import Segments.Replay.D11.Block20
public import Segments.Replay.D11.Block21
public import Segments.Replay.D11.Block22

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D11 in
theorem verified11 : verified 10 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine part1 (combine
    (combine (combine (combine (combine part2 (combine part3 (combine (combine part4 (combine (combine
    (combine (combine part5 (combine part6 part7)) part8) (combine (combine (combine part9 (combine part10
    part11)) part12) (combine part13 part14))) part15)) part16))) (combine part17 (combine (combine
    (combine (combine (combine (combine part18 (combine (combine (combine part19 part20) part21) (combine
    part22 part23))) (combine part24 (combine (combine part25 (combine part26 part27)) part28))) (combine
    part29 (combine part30 part31))) (combine part32 (combine (combine (combine (combine (combine part33
    part34) part35) (combine part36 part37)) part38) (combine (combine (combine part39 part40) part41)
    part42)))) part43) (combine (combine (combine part44 (combine (combine part45 (combine part46 part47))
    (combine part48 (combine part49 part50)))) part51) (combine part52 (combine (combine (combine (combine
    part53 part54) part55) (combine part56 part57)) part58)))))) part59) (combine (combine (combine part60
    (combine (combine part61 (combine (combine (combine (combine part62 part63) part64) part65) (combine
    part66 (combine part67 part68)))) (combine part69 (combine part70 part71)))) part72) (combine (combine
    (combine part73 (combine (combine part74 (combine part75 part76)) part77)) part78) (combine (combine
    (combine (combine part79 part80) part81) (combine part82 (combine part83 part84))) part85)))) part86))
    part87) (combine (combine (combine (combine (combine part88 (combine (combine part89 (combine part90
    part91)) part92)) part93) (combine part94 (combine part95 part96))) part97) part98)) part99) part100)
    part101) part102) part103) part104)

end Segments.Subdivision
