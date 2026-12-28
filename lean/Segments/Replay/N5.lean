-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D5.Block1
public import Segments.Replay.D5.Block2
public import Segments.Replay.D5.Block3
public import Segments.Replay.D5.Block4
public import Segments.Replay.D5.Block5
public import Segments.Replay.D5.Block6
public import Segments.Replay.D5.Block7
public import Segments.Replay.D5.Block8
public import Segments.Replay.D5.Block9
public import Segments.Replay.D5.Block10
public import Segments.Replay.D5.Block11
public import Segments.Replay.D5.Block12
public import Segments.Replay.D5.Block13
public import Segments.Replay.D5.Block14
public import Segments.Replay.D5.Block15
public import Segments.Replay.D5.Block16
public import Segments.Replay.D5.Block17
public import Segments.Replay.D5.Block18
public import Segments.Replay.D5.Block19
public import Segments.Replay.D5.Block20
public import Segments.Replay.D5.Block21
public import Segments.Replay.D5.Block22
public import Segments.Replay.D5.Block23
public import Segments.Replay.D5.Block24
public import Segments.Replay.D5.Block25
public import Segments.Replay.D5.Block26
public import Segments.Replay.D5.Block27
public import Segments.Replay.D5.Block28
public import Segments.Replay.D5.Block29
public import Segments.Replay.D5.Block30
public import Segments.Replay.D5.Block31
public import Segments.Replay.D5.Block32
public import Segments.Replay.D5.Block33
public import Segments.Replay.D5.Block34
public import Segments.Replay.D5.Block35
public import Segments.Replay.D5.Block36
public import Segments.Replay.D5.Block37
public import Segments.Replay.D5.Block38
public import Segments.Replay.D5.Block39

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D5 in
theorem verified5 : verified 4 = true := by
  unfold verified
  exact
    (combine (combine (combine (combine (combine (combine (combine part1 (combine (combine (combine part2
    (combine (combine (combine part3 (combine (combine part4 part5) (combine part6 (combine (combine
    (combine part7 part8) (combine part9 (combine part10 part11))) (combine part12 (combine part13
    part14)))))) part15) (combine (combine (combine (combine part16 part17) (combine (combine (combine
    (combine part18 (combine part19 part20)) (combine part21 (combine part22 part23))) (combine (combine
    (combine part24 part25) (combine part26 part27)) (combine (combine part28 part29) (combine part30
    part31)))) (combine (combine (combine part32 part33) (combine part34 part35)) (combine (combine
    (combine part36 part37) (combine part38 part39)) (combine (combine part40 part41) (combine part42
    part43)))))) (combine (combine part44 part45) (combine (combine (combine part46 part47) (combine
    (combine (combine part48 part49) (combine part50 part51)) (combine (combine part52 part53) (combine
    part54 part55)))) (combine (combine part56 part57) (combine (combine (combine part58 part59) part60)
    part61))))) (combine (combine (combine (combine (combine part62 (combine (combine part63 part64)
    part65)) part66) (combine (combine (combine (combine part67 part68) part69) (combine (combine part70
    part71) part72)) part73)) part74) (combine (combine (combine (combine (combine part75 part76) part77)
    (combine part78 part79)) (combine (combine part80 part81) (combine part82 part83))) (combine (combine
    part84 part85) (combine (combine part86 part87) part88))))))) (combine part89 (combine (combine
    (combine (combine (combine part90 part91) (combine (combine (combine part92 part93) (combine part94
    part95)) (combine (combine part96 part97) (combine part98 part99)))) (combine (combine part100 part101)
    (combine (combine (combine part102 part103) (combine part104 part105)) (combine (combine part106
    part107) (combine part108 part109))))) (combine (combine (combine (combine (combine part110 part111)
    (combine part112 part113)) (combine (combine part114 part115) (combine part116 part117))) (combine
    (combine part118 part119) (combine part120 part121))) (combine (combine (combine (combine part122
    part123) (combine part124 part125)) (combine (combine part126 part127) part128)) (combine part129
    part130)))) (combine (combine (combine part131 (combine (combine part132 part133) part134)) (combine
    part135 (combine part136 part137))) (combine (combine (combine part138 part139) (combine part140
    part141)) (combine (combine part142 part143) (combine part144 part145))))))) (combine part146 (combine
    (combine (combine (combine (combine (combine part147 part148) part149) (combine (combine part150
    part151) part152)) part153) (combine (combine (combine (combine part154 part155) part156) (combine
    (combine part157 part158) part159)) (combine part160 part161))) part162)))) part163) (combine (combine
    (combine (combine (combine part164 (combine (combine (combine (combine part165 (combine part166
    part167)) (combine part168 part169)) (combine (combine (combine part170 part171) (combine part172
    part173)) (combine (combine part174 part175) (combine part176 part177)))) (combine (combine part178
    part179) (combine part180 part181)))) (combine part182 (combine (combine part183 (combine part184
    part185)) (combine part186 (combine part187 part188))))) (combine (combine (combine (combine (combine
    (combine (combine part189 part190) part191) (combine part192 part193)) (combine part194 part195))
    (combine (combine part196 part197) (combine part198 part199))) (combine part200 (combine part201
    part202))) (combine (combine (combine (combine part203 part204) (combine part205 part206)) (combine
    (combine part207 part208) (combine part209 part210))) (combine (combine part211 part212) (combine
    part213 part214))))) (combine (combine (combine part215 (combine part216 part217)) part218) (combine
    (combine (combine (combine part219 (combine part220 part221)) part222) (combine (combine part223
    part224) (combine part225 part226))) (combine (combine part227 part228) (combine part229 part230)))))
    (combine (combine (combine part231 (combine (combine part232 part233) part234)) part235) (combine
    (combine (combine (combine part236 part237) part238) (combine part239 part240)) (combine (combine
    part241 part242) part243))))) (combine part244 (combine part245 part246))) part247) part248) part249)

end Segments.Subdivision
