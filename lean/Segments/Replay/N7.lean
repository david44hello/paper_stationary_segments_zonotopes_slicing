-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D7.Block1
public import Segments.Replay.D7.Block2
public import Segments.Replay.D7.Block3
public import Segments.Replay.D7.Block4
public import Segments.Replay.D7.Block5
public import Segments.Replay.D7.Block6
public import Segments.Replay.D7.Block7
public import Segments.Replay.D7.Block8
public import Segments.Replay.D7.Block9
public import Segments.Replay.D7.Block10
public import Segments.Replay.D7.Block11
public import Segments.Replay.D7.Block12
public import Segments.Replay.D7.Block13
public import Segments.Replay.D7.Block14
public import Segments.Replay.D7.Block15
public import Segments.Replay.D7.Block16
public import Segments.Replay.D7.Block17

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D7 in
theorem verified7 : verified 6 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine part1 (combine
    (combine part2 (combine part3 (combine (combine (combine part4 (combine (combine part5 part6) part7))
    part8) (combine (combine (combine (combine (combine part9 (combine part10 part11)) part12) (combine
    (combine (combine part13 part14) part15) (combine (combine (combine (combine part16 part17) part18)
    (combine part19 (combine (combine part20 part21) (combine part22 part23)))) part24))) (combine part25
    (combine (combine (combine (combine part26 (combine part27 part28)) part29) (combine (combine (combine
    part30 (combine part31 part32)) part33) (combine (combine (combine part34 (combine part35 part36))
    part37) (combine part38 (combine part39 part40))))) (combine part41 (combine (combine part42 (combine
    part43 part44)) (combine part45 part46)))))) (combine part47 (combine (combine part48 (combine (combine
    part49 (combine (combine part50 part51) part52)) part53)) part54)))))) part55)) part56) (combine
    (combine (combine (combine (combine part57 (combine (combine (combine (combine part58 (combine (combine
    part59 (combine part60 part61)) part62)) part63) (combine (combine (combine (combine (combine (combine
    part64 (combine part65 part66)) part67) (combine part68 part69)) (combine (combine part70 part71)
    (combine part72 part73))) part74) (combine (combine (combine part75 part76) part77) (combine (combine
    (combine part78 part79) part80) (combine part81 part82))))) (combine part83 (combine (combine part84
    (combine part85 part86)) part87)))) (combine part88 (combine part89 part90))) (combine (combine
    (combine part91 (combine (combine (combine (combine part92 part93) part94) (combine part95 part96))
    part97)) part98) (combine (combine (combine (combine part99 part100) (combine part101 part102))
    (combine part103 part104)) part105))) (combine part106 (combine (combine part107 (combine part108
    part109)) part110))) (combine part111 (combine part112 part113)))) part114) (combine (combine (combine
    part115 (combine part116 part117)) part118) part119)) part120) part121) part122) part123)

end Segments.Subdivision
