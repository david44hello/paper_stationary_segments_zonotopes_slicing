-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D12.Block1
public import Segments.Replay.D12.Block2
public import Segments.Replay.D12.Block3
public import Segments.Replay.D12.Block4
public import Segments.Replay.D12.Block5
public import Segments.Replay.D12.Block6
public import Segments.Replay.D12.Block7
public import Segments.Replay.D12.Block8
public import Segments.Replay.D12.Block9
public import Segments.Replay.D12.Block10
public import Segments.Replay.D12.Block11
public import Segments.Replay.D12.Block12
public import Segments.Replay.D12.Block13
public import Segments.Replay.D12.Block14
public import Segments.Replay.D12.Block15
public import Segments.Replay.D12.Block16
public import Segments.Replay.D12.Block17

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D12 in
theorem verified12 : verified 11 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine part1 (combine
    (combine (combine (combine (combine (combine (combine part2 (combine part3 (combine part4 (combine
    part5 (combine part6 (combine part7 part8)))))) (combine part9 (combine (combine part10 (combine
    (combine part11 (combine (combine part12 part13) (combine part14 (combine part15 part16)))) part17))
    part18))) (combine part19 (combine (combine (combine (combine part20 (combine (combine part21 (combine
    (combine part22 part23) part24)) part25)) part26) (combine (combine (combine (combine (combine part27
    part28) (combine part29 (combine part30 part31))) part32) (combine (combine part33 part34) (combine
    part35 part36))) part37)) part38))) (combine part39 (combine (combine (combine (combine (combine
    (combine part40 (combine part41 part42)) (combine part43 (combine part44 part45))) part46) (combine
    part47 (combine (combine (combine part48 part49) part50) (combine part51 part52)))) part53) (combine
    (combine (combine part54 (combine (combine part55 (combine part56 part57)) part58)) part59) (combine
    part60 (combine (combine part61 part62) part63)))))) part64) (combine (combine (combine part65 (combine
    (combine part66 (combine (combine part67 part68) (combine part69 (combine part70 part71)))) part72))
    part73) (combine (combine (combine part74 (combine (combine part75 part76) part77)) part78) (combine
    (combine (combine part79 part80) part81) part82)))) part83)) part84) (combine (combine (combine
    (combine (combine part85 (combine (combine part86 (combine part87 part88)) part89)) part90) (combine
    part91 part92)) part93) part94)) part95) part96) part97) part98) part99) part100)

end Segments.Subdivision
