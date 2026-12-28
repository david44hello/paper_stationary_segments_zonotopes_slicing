-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D3.Block1
public import Segments.Replay.D3.Block2
public import Segments.Replay.D3.Block3
public import Segments.Replay.D3.Block4
public import Segments.Replay.D3.Block5
public import Segments.Replay.D3.Block6
public import Segments.Replay.D3.Block7
public import Segments.Replay.D3.Block8
public import Segments.Replay.D3.Block9
public import Segments.Replay.D3.Block10
public import Segments.Replay.D3.Block11
public import Segments.Replay.D3.Block12
public import Segments.Replay.D3.Block13
public import Segments.Replay.D3.Block14
public import Segments.Replay.D3.Block15
public import Segments.Replay.D3.Block16
public import Segments.Replay.D3.Block17
public import Segments.Replay.D3.Block18
public import Segments.Replay.D3.Block19
public import Segments.Replay.D3.Block20
public import Segments.Replay.D3.Block21
public import Segments.Replay.D3.Block22
public import Segments.Replay.D3.Block23

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D3 in
theorem verified3 : ThreeTest.verified = true := by
  unfold ThreeTest.verified
  exact
    (combine (combine (combine (combine (combine (combine (combine (combine (combine part1 part2) part3)
    (combine part4 part5)) (combine part6 (combine (combine part7 (combine part8 (combine part9 part10)))
    (combine part11 (combine (combine part12 part13) part14))))) (combine part15 (combine (combine part16
    (combine (combine (combine part17 part18) (combine (combine part19 part20) part21)) part22))
    part23))) (combine part24 (combine (combine (combine (combine (combine (combine (combine part25
    part26) (combine part27 part28)) (combine part29 part30)) (combine part31 (combine part32 part33)))
    (combine part34 (combine part35 part36))) (combine (combine part37 part38) (combine (combine part39
    part40) (combine part41 part42)))) (combine part43 (combine part44 part45))))) (combine (combine
    (combine part46 (combine part47 part48)) part49) (combine (combine (combine (combine (combine
    (combine part50 part51) (combine part52 part53)) (combine (combine (combine part54 part55) (combine
    part56 (combine part57 part58))) (combine (combine part59 part60) part61))) part62) (combine (combine
    (combine (combine (combine part63 part64) (combine part65 part66)) (combine (combine part67 part68)
    (combine part69 part70))) (combine (combine (combine part71 part72) part73) (combine (combine part74
    part75) (combine part76 part77)))) (combine part78 part79))) part80))) (combine part81 (combine
    (combine (combine (combine (combine (combine part82 (combine (combine part83 part84) (combine part85
    part86))) part87) (combine (combine part88 part89) (combine part90 part91))) part92) (combine part93
    part94)) part95))) part96)

end Segments.Subdivision
