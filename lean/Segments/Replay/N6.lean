-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D6.Block1
public import Segments.Replay.D6.Block2
public import Segments.Replay.D6.Block3
public import Segments.Replay.D6.Block4
public import Segments.Replay.D6.Block5
public import Segments.Replay.D6.Block6
public import Segments.Replay.D6.Block7
public import Segments.Replay.D6.Block8
public import Segments.Replay.D6.Block9
public import Segments.Replay.D6.Block10
public import Segments.Replay.D6.Block11
public import Segments.Replay.D6.Block12
public import Segments.Replay.D6.Block13
public import Segments.Replay.D6.Block14
public import Segments.Replay.D6.Block15
public import Segments.Replay.D6.Block16
public import Segments.Replay.D6.Block17
public import Segments.Replay.D6.Block18
public import Segments.Replay.D6.Block19
public import Segments.Replay.D6.Block20

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D6 in
theorem verified6 : verified 5 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine part1 (combine
    (combine part2 (combine part3 (combine part4 (combine part5 part6)))) part7)) part8) (combine (combine
    (combine (combine (combine part9 (combine (combine part10 (combine (combine (combine (combine part11
    (combine part12 part13)) (combine part14 part15)) (combine part16 (combine (combine (combine part17
    part18) (combine part19 (combine part20 part21))) part22))) (combine (combine part23 part24) (combine
    (combine (combine (combine part25 (combine part26 part27)) part28) (combine (combine (combine part29
    (combine part30 part31)) part32) (combine (combine part33 part34) part35))) (combine (combine part36
    part37) (combine (combine part38 (combine part39 part40)) (combine part41 part42))))))) (combine part43
    (combine (combine part44 (combine (combine part45 (combine part46 part47)) (combine part48 (combine
    part49 part50)))) (combine part51 (combine part52 part53)))))) (combine part54 (combine (combine part55
    (combine (combine part56 part57) part58)) part59))) (combine (combine (combine (combine (combine part60
    (combine (combine part61 (combine (combine (combine part62 part63) (combine (combine part64 part65)
    part66)) part67)) part68)) part69) (combine (combine (combine (combine (combine (combine part70 part71)
    part72) (combine (combine part73 part74) (combine part75 part76))) (combine part77 (combine part78
    part79))) (combine (combine (combine part80 part81) part82) (combine (combine part83 part84) part85)))
    part86)) part87) (combine (combine (combine (combine (combine (combine part88 part89) (combine part90
    part91)) (combine part92 part93)) (combine (combine (combine part94 part95) part96) (combine part97
    part98))) (combine (combine part99 part100) (combine part101 part102))) (combine part103 (combine
    (combine part104 part105) part106))))) (combine part107 (combine (combine (combine (combine (combine
    part108 part109) (combine part110 part111)) part112) (combine (combine part113 part114) part115))
    (combine part116 (combine part117 part118))))) (combine part119 (combine (combine (combine part120
    part121) (combine part122 part123)) part124)))) part125) (combine (combine (combine (combine (combine
    part126 (combine part127 part128)) part129) (combine (combine (combine part130 part131) part132)
    (combine part133 part134))) (combine part135 (combine part136 part137))) (combine part138 (combine
    part139 part140)))) part141) part142) part143) part144)

end Segments.Subdivision
