-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D9.Block1
public import Segments.Replay.D9.Block2
public import Segments.Replay.D9.Block3
public import Segments.Replay.D9.Block4
public import Segments.Replay.D9.Block5
public import Segments.Replay.D9.Block6
public import Segments.Replay.D9.Block7
public import Segments.Replay.D9.Block8
public import Segments.Replay.D9.Block9
public import Segments.Replay.D9.Block10
public import Segments.Replay.D9.Block11
public import Segments.Replay.D9.Block12

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D9 in
theorem verified9 : verified 8 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine part1 (combine
    (combine (combine (combine part2 (combine part3 (combine part4 (combine (combine (combine part5
    (combine part6 part7)) part8) (combine part9 (combine (combine (combine (combine part10 (combine part11
    part12)) part13) (combine (combine part14 part15) (combine part16 part17))) part18)))))) part19)
    (combine (combine (combine part20 (combine (combine part21 (combine (combine (combine (combine part22
    (combine (combine part23 part24) (combine part25 part26))) (combine part27 (combine part28 part29)))
    (combine part30 (combine (combine part31 (combine part32 part33)) part34))) (combine part35 (combine
    (combine (combine (combine part36 part37) part38) part39) (combine part40 (combine part41 part42))))))
    (combine part43 (combine (combine part44 (combine (combine part45 part46) part47)) part48)))) part49)
    (combine (combine (combine part50 (combine (combine (combine (combine part51 (combine part52 part53))
    part54) (combine (combine (combine part55 part56) part57) part58)) part59)) part60) (combine (combine
    (combine (combine (combine part61 (combine part62 part63)) (combine part64 part65)) part66) (combine
    part67 (combine (combine part68 part69) part70))) part71)))) part72)) part73) (combine (combine
    (combine (combine (combine part74 (combine (combine (combine part75 part76) (combine (combine part77
    part78) (combine part79 part80))) part81)) part82) (combine (combine (combine part83 part84) part85)
    (combine (combine part86 part87) part88))) part89) part90)) part91) part92) part93) part94) part95)
    part96)

end Segments.Subdivision
