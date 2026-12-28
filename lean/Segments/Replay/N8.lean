-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D8.Block1
public import Segments.Replay.D8.Block2
public import Segments.Replay.D8.Block3
public import Segments.Replay.D8.Block4
public import Segments.Replay.D8.Block5
public import Segments.Replay.D8.Block6
public import Segments.Replay.D8.Block7
public import Segments.Replay.D8.Block8
public import Segments.Replay.D8.Block9
public import Segments.Replay.D8.Block10
public import Segments.Replay.D8.Block11
public import Segments.Replay.D8.Block12
public import Segments.Replay.D8.Block13
public import Segments.Replay.D8.Block14

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D8 in
theorem verified8 : verified 7 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine part1 (combine
    (combine part2 (combine (combine (combine part3 (combine (combine part4 (combine (combine part5 part6)
    (combine part7 (combine (combine part8 part9) (combine part10 (combine part11 (combine part12
    part13))))))) (combine part14 (combine (combine part15 (combine (combine part16 (combine part17
    part18)) part19)) part20)))) part21) (combine (combine (combine part22 (combine (combine (combine
    (combine (combine (combine part23 (combine part24 part25)) part26) (combine (combine (combine part27
    part28) (combine part29 part30)) part31)) part32) (combine (combine (combine part33 (combine (combine
    (combine part34 part35) part36) (combine part37 part38))) (combine part39 (combine (combine part40
    part41) part42))) (combine part43 (combine (combine part44 (combine part45 part46)) part47)))) part48))
    part49) (combine (combine (combine (combine (combine (combine part50 part51) (combine (combine (combine
    part52 part53) part54) (combine part55 (combine part56 part57)))) (combine part58 (combine (combine
    part59 part60) part61))) (combine part62 (combine (combine part63 (combine part64 part65)) part66)))
    (combine (combine part67 part68) (combine (combine (combine part69 part70) part71) (combine part72
    (combine part73 part74))))) part75)))) part76)) part77) (combine (combine (combine (combine (combine
    part78 (combine (combine (combine (combine part79 (combine part80 part81)) part82) (combine (combine
    (combine (combine part83 part84) part85) part86) (combine part87 part88))) (combine part89 (combine
    part90 part91)))) part92) (combine (combine (combine part93 (combine (combine part94 part95) part96))
    part97) (combine (combine (combine part98 part99) part100) part101))) (combine part102 (combine part103
    part104))) part105)) part106) (combine (combine part107 part108) part109)) part110) part111) part112)
    part113)

end Segments.Subdivision
