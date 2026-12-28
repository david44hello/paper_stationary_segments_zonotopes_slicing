-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Replay.D4.Block1
public import Segments.Replay.D4.Block2
public import Segments.Replay.D4.Block3
public import Segments.Replay.D4.Block4
public import Segments.Replay.D4.Block5
public import Segments.Replay.D4.Block6
public import Segments.Replay.D4.Block7
public import Segments.Replay.D4.Block8
public import Segments.Replay.D4.Block9
public import Segments.Replay.D4.Block10
public import Segments.Replay.D4.Block11
public import Segments.Replay.D4.Block12
public import Segments.Replay.D4.Block13
public import Segments.Replay.D4.Block14
public import Segments.Replay.D4.Block15
public import Segments.Replay.D4.Block16
public import Segments.Replay.D4.Block17
public import Segments.Replay.D4.Block18
public import Segments.Replay.D4.Block19
public import Segments.Replay.D4.Block20
public import Segments.Replay.D4.Block21
public import Segments.Replay.D4.Block22
public import Segments.Replay.D4.Block23
public import Segments.Replay.D4.Block24
public import Segments.Replay.D4.Block25
public import Segments.Replay.D4.Block26
public import Segments.Replay.D4.Block27
public import Segments.Replay.D4.Block28
public import Segments.Replay.D4.Block29
public import Segments.Replay.D4.Block30
public import Segments.Replay.D4.Block31
public import Segments.Replay.D4.Block32
public import Segments.Replay.D4.Block33
public import Segments.Replay.D4.Block34
public import Segments.Replay.D4.Block35
public import Segments.Replay.D4.Block36
public import Segments.Replay.D4.Block37
public import Segments.Replay.D4.Block38
public import Segments.Replay.D4.Block39
public import Segments.Replay.D4.Block40
public import Segments.Replay.D4.Block41
public import Segments.Replay.D4.Block42
public import Segments.Replay.D4.Block43
public import Segments.Replay.D4.Block44
public import Segments.Replay.D4.Block45
public import Segments.Replay.D4.Block46
public import Segments.Replay.D4.Block47
public import Segments.Replay.D4.Block48
public import Segments.Replay.D4.Block49
public import Segments.Replay.D4.Block50
public import Segments.Replay.D4.Block51
public import Segments.Replay.D4.Block52
public import Segments.Replay.D4.Block53
public import Segments.Replay.D4.Block54
public import Segments.Replay.D4.Block55
public import Segments.Replay.D4.Block56
public import Segments.Replay.D4.Block57
public import Segments.Replay.D4.Block58
public import Segments.Replay.D4.Block59
public import Segments.Replay.D4.Block60
public import Segments.Replay.D4.Block61
public import Segments.Replay.D4.Block62
public import Segments.Replay.D4.Block63
public import Segments.Replay.D4.Block64
public import Segments.Replay.D4.Block65
public import Segments.Replay.D4.Block66
public import Segments.Replay.D4.Block67
public import Segments.Replay.D4.Block68
public import Segments.Replay.D4.Block69
public import Segments.Replay.D4.Block70
public import Segments.Replay.D4.Block71
public import Segments.Replay.D4.Block72
public import Segments.Replay.D4.Block73
public import Segments.Replay.D4.Block74
public import Segments.Replay.D4.Block75
public import Segments.Replay.D4.Block76
public import Segments.Replay.D4.Block77
public import Segments.Replay.D4.Block78
public import Segments.Replay.D4.Block79
public import Segments.Replay.D4.Block80
public import Segments.Replay.D4.Block81
public import Segments.Replay.D4.Block82
public import Segments.Replay.D4.Block83
public import Segments.Replay.D4.Block84
public import Segments.Replay.D4.Block85

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

open D4 in
theorem verified4 : Four.verified = true := by
  unfold Four.verified
  exact
    (combine (combine (combine (combine (combine (combine (combine part1 (combine (combine (combine part2
    (combine part3 (combine part4 (combine part5 part6)))) (combine part7 (combine (combine part8
    (combine part9 (combine part10 part11))) (combine (combine part12 (combine part13 (combine part14
    part15))) (combine (combine part16 part17) (combine (combine part18 part19) (combine part20
    part21))))))) (combine part22 (combine (combine (combine (combine (combine part23 part24) (combine
    (combine part25 part26) part27)) part28) (combine (combine (combine (combine part29 part30) part31)
    (combine (combine part32 part33) part34)) (combine part35 (combine part36 part37)))) part38))))
    part39) (combine (combine (combine (combine (combine (combine (combine part40 (combine part41
    part42)) (combine part43 (combine (combine part44 (combine (combine part45 (combine part46 part47))
    (combine part48 (combine (combine part49 part50) part51)))) (combine part52 (combine (combine part53
    part54) (combine (combine part55 part56) (combine (combine part57 part58) (combine part59
    part60)))))))) (combine (combine (combine (combine (combine part61 part62) (combine (combine part63
    part64) (combine part65 (combine part66 part67)))) (combine (combine (combine part68 part69) (combine
    part70 (combine part71 part72))) (combine (combine (combine part73 part74) (combine part75 part76))
    (combine (combine part77 part78) (combine part79 part80))))) (combine (combine (combine part81
    (combine part82 part83)) (combine part84 (combine part85 part86))) (combine (combine (combine
    (combine part87 part88) part89) (combine (combine part90 part91) (combine part92 part93))) (combine
    (combine part94 (combine part95 part96)) (combine (combine part97 part98) (combine part99
    part100)))))) (combine (combine (combine (combine (combine (combine part101 part102) (combine part103
    part104)) (combine part105 (combine part106 part107))) (combine (combine (combine part108 part109)
    (combine part110 part111)) (combine (combine part112 (combine part113 part114)) (combine part115
    part116)))) (combine (combine (combine (combine part117 (combine part118 part119)) (combine (combine
    part120 part121) (combine part122 part123))) (combine (combine (combine part124 part125) (combine
    part126 part127)) (combine (combine part128 part129) (combine part130 part131)))) (combine (combine
    (combine (combine part132 part133) (combine part134 part135)) (combine (combine part136 part137)
    (combine part138 part139))) (combine (combine (combine part140 part141) (combine part142 part143))
    (combine (combine part144 part145) (combine part146 part147)))))) (combine (combine (combine (combine
    (combine part148 part149) (combine part150 part151)) (combine (combine part152 part153) (combine
    part154 part155))) (combine (combine (combine part156 part157) (combine part158 part159)) (combine
    (combine part160 (combine part161 part162)) (combine (combine part163 part164) (combine part165
    part166))))) (combine (combine (combine (combine (combine part167 part168) (combine part169 part170))
    (combine (combine part171 part172) (combine part173 part174))) (combine (combine (combine part175
    part176) (combine part177 part178)) (combine (combine part179 part180) (combine part181 part182))))
    (combine (combine (combine part183 (combine part184 part185)) (combine part186 (combine part187
    part188))) (combine (combine (combine part189 part190) (combine part191 part192)) (combine (combine
    part193 part194) (combine part195 part196))))))))) (combine (combine (combine part197 (combine
    (combine (combine part198 part199) (combine (combine part200 (combine part201 part202)) (combine
    (combine part203 part204) (combine part205 part206)))) (combine (combine part207 part208) (combine
    (combine part209 part210) part211)))) (combine part212 (combine part213 part214))) (combine (combine
    (combine (combine (combine (combine (combine (combine part215 part216) part217) (combine (combine
    part218 part219) (combine part220 part221))) (combine part222 (combine part223 part224))) (combine
    (combine (combine (combine part225 part226) (combine part227 part228)) (combine (combine part229
    part230) (combine part231 part232))) (combine (combine (combine part233 part234) part235) (combine
    (combine part236 part237) (combine part238 part239))))) (combine (combine (combine (combine part240
    part241) (combine part242 part243)) (combine part244 (combine part245 part246))) (combine (combine
    part247 (combine part248 part249)) (combine part250 part251)))) (combine (combine (combine (combine
    (combine (combine part252 part253) (combine part254 part255)) (combine (combine part256 part257)
    (combine part258 part259))) (combine (combine (combine part260 part261) (combine part262 part263))
    (combine (combine part264 part265) (combine part266 part267)))) (combine (combine (combine (combine
    part268 part269) (combine part270 part271)) (combine (combine part272 part273) (combine part274
    (combine part275 part276)))) (combine (combine (combine part277 part278) (combine part279 part280))
    (combine (combine part281 (combine part282 part283)) (combine (combine part284 part285) (combine
    (combine part286 part287) (combine part288 part289))))))) (combine (combine (combine (combine
    (combine part290 part291) part292) (combine (combine part293 part294) (combine part295 part296)))
    (combine part297 (combine part298 part299))) (combine (combine (combine (combine part300 part301)
    (combine part302 part303)) (combine (combine (combine part304 part305) (combine (combine part306
    part307) part308)) (combine (combine part309 part310) part311))) (combine (combine (combine part312
    part313) part314) (combine (combine (combine part315 part316) part317) (combine part318
    part319))))))) (combine (combine (combine part320 (combine (combine (combine part321 part322)
    part323) part324)) part325) (combine (combine (combine part326 part327) (combine part328 part329))
    (combine part330 part331)))))) (combine (combine (combine (combine (combine (combine (combine part332
    (combine part333 part334)) (combine part335 (combine part336 part337))) (combine (combine (combine
    (combine part338 part339) (combine part340 part341)) (combine (combine part342 part343) (combine
    part344 part345))) (combine (combine (combine part346 part347) (combine part348 part349)) (combine
    (combine part350 part351) (combine part352 part353))))) (combine (combine (combine part354 part355)
    part356) (combine (combine (combine part357 part358) (combine (combine part359 part360) part361))
    (combine part362 part363)))) (combine (combine (combine (combine (combine (combine part364 (combine
    part365 part366)) (combine (combine part367 part368) (combine part369 part370))) (combine (combine
    (combine part371 part372) (combine part373 part374)) (combine (combine part375 part376) (combine
    part377 part378)))) (combine (combine (combine (combine part379 part380) part381) (combine part382
    part383)) (combine (combine part384 part385) (combine part386 (combine part387 part388))))) (combine
    (combine (combine (combine (combine part389 part390) (combine part391 part392)) (combine (combine
    part393 part394) (combine part395 part396))) (combine (combine (combine part397 part398) (combine
    part399 part400)) (combine (combine part401 (combine part402 part403)) (combine (combine part404
    part405) (combine part406 (combine part407 part408)))))) (combine (combine (combine (combine part409
    part410) (combine part411 part412)) (combine (combine part413 part414) (combine part415 part416)))
    (combine (combine (combine (combine part417 part418) (combine part419 part420)) (combine (combine
    part421 (combine part422 part423)) (combine (combine part424 part425) (combine part426 part427))))
    (combine (combine (combine part428 (combine part429 part430)) (combine part431 (combine part432
    part433))) (combine (combine (combine part434 part435) (combine part436 part437)) (combine (combine
    part438 part439) (combine part440 part441)))))))) (combine (combine (combine (combine (combine
    part442 part443) (combine part444 part445)) (combine (combine part446 (combine part447 part448))
    (combine (combine part449 part450) (combine part451 part452)))) (combine (combine part453 part454)
    (combine (combine part455 part456) part457))) (combine (combine (combine (combine (combine part458
    part459) (combine part460 part461)) (combine (combine part462 part463) (combine part464 part465)))
    (combine (combine (combine (combine part466 (combine part467 part468)) (combine part469 (combine
    part470 part471))) (combine (combine (combine part472 part473) (combine part474 part475)) (combine
    (combine part476 part477) (combine part478 part479)))) (combine (combine (combine part480 (combine
    part481 part482)) (combine part483 part484)) (combine (combine (combine part485 part486) (combine
    part487 part488)) part489)))) (combine (combine (combine part490 (combine part491 part492)) part493)
    (combine (combine (combine part494 (combine part495 part496)) part497) (combine part498
    part499))))))) (combine (combine part500 part501) (combine (combine (combine part502 part503)
    (combine (combine part504 part505) part506)) part507))) (combine (combine (combine (combine (combine
    (combine (combine (combine (combine part508 (combine part509 (combine part510 part511))) (combine
    (combine part512 (combine part513 part514)) (combine (combine part515 part516) (combine part517
    part518)))) (combine (combine (combine (combine part519 part520) (combine part521 part522)) (combine
    (combine part523 part524) (combine part525 part526))) (combine (combine (combine part527 part528)
    (combine part529 part530)) (combine (combine part531 part532) (combine part533 part534))))) (combine
    (combine (combine (combine (combine part535 part536) (combine part537 part538)) (combine (combine
    part539 part540) (combine part541 part542))) (combine (combine (combine part543 part544) (combine
    part545 part546)) (combine (combine part547 part548) (combine part549 part550)))) (combine (combine
    (combine (combine part551 part552) (combine part553 part554)) (combine (combine part555 part556)
    (combine part557 part558))) (combine (combine (combine part559 part560) (combine part561 part562))
    (combine (combine part563 part564) (combine part565 part566)))))) (combine (combine (combine (combine
    (combine (combine part567 part568) (combine part569 part570)) (combine (combine part571 part572)
    (combine part573 part574))) (combine (combine (combine part575 part576) (combine part577 part578))
    (combine (combine part579 part580) (combine part581 part582)))) (combine (combine (combine (combine
    part583 part584) (combine part585 part586)) (combine (combine part587 part588) (combine part589
    part590))) (combine (combine (combine part591 part592) (combine part593 part594)) (combine (combine
    part595 part596) (combine part597 part598))))) (combine (combine (combine (combine (combine part599
    part600) (combine part601 part602)) (combine (combine part603 part604) (combine part605 part606)))
    (combine (combine (combine part607 part608) (combine part609 part610)) (combine (combine part611
    (combine part612 part613)) (combine (combine part614 part615) (combine part616 part617))))) (combine
    (combine (combine (combine part618 part619) (combine part620 (combine part621 part622))) (combine
    (combine part623 (combine part624 part625)) (combine (combine part626 part627) part628))) (combine
    (combine (combine (combine part629 part630) part631) part632) (combine part633 part634)))))) (combine
    (combine (combine (combine (combine (combine (combine part635 part636) (combine part637 part638))
    (combine (combine part639 part640) (combine part641 part642))) (combine part643 (combine (combine
    part644 part645) part646))) (combine (combine (combine (combine part647 part648) (combine part649
    part650)) (combine (combine part651 part652) (combine part653 part654))) (combine (combine (combine
    part655 part656) part657) (combine (combine part658 (combine part659 part660)) (combine part661
    part662))))) (combine (combine part663 part664) (combine part665 part666))) (combine (combine
    (combine (combine (combine (combine part667 (combine part668 part669)) (combine (combine part670
    part671) part672)) (combine (combine part673 part674) part675)) (combine (combine (combine part676
    part677) part678) (combine part679 part680))) (combine (combine (combine part681 part682) (combine
    part683 part684)) (combine (combine part685 part686) (combine part687 part688)))) (combine (combine
    (combine part689 part690) part691) (combine (combine part692 part693) part694))))) (combine (combine
    (combine (combine (combine (combine (combine (combine part695 part696) (combine part697 part698))
    (combine (combine part699 part700) (combine part701 part702))) (combine (combine (combine part703
    part704) (combine part705 (combine part706 part707))) (combine (combine part708 part709) (combine
    (combine part710 part711) (combine part712 part713))))) (combine (combine (combine (combine part714
    part715) (combine part716 part717)) (combine part718 part719)) (combine (combine (combine part720
    (combine part721 part722)) (combine part723 part724)) (combine (combine (combine part725 part726)
    part727) part728)))) (combine (combine (combine (combine (combine (combine part729 part730) (combine
    part731 part732)) part733) (combine part734 part735)) (combine (combine part736 part737) (combine
    part738 part739))) (combine (combine (combine part740 part741) (combine part742 part743)) (combine
    (combine part744 part745) (combine part746 part747))))) (combine (combine (combine part748 part749)
    (combine part750 part751)) (combine (combine part752 part753) (combine part754 part755)))) (combine
    (combine (combine (combine (combine (combine part756 part757) (combine part758 part759)) (combine
    (combine part760 part761) (combine part762 part763))) (combine (combine (combine part764 part765)
    (combine part766 part767)) (combine (combine part768 part769) part770))) (combine (combine (combine
    part771 part772) part773) (combine part774 part775))) (combine (combine (combine part776 part777)
    (combine part778 part779)) (combine (combine part780 part781) (combine part782 part783)))))) (combine
    (combine (combine (combine (combine part784 (combine part785 part786)) part787) (combine (combine
    (combine part788 part789) (combine part790 part791)) (combine part792 part793))) (combine (combine
    part794 part795) (combine part796 part797))) (combine (combine (combine (combine (combine part798
    part799) (combine part800 part801)) (combine (combine part802 part803) (combine part804 part805)))
    (combine (combine (combine part806 part807) (combine part808 part809)) (combine (combine part810
    part811) (combine part812 part813)))) (combine (combine (combine part814 part815) part816) (combine
    (combine (combine part817 part818) part819) part820))))) (combine (combine (combine (combine (combine
    part821 (combine part822 part823)) (combine part824 part825)) (combine (combine (combine (combine
    part826 part827) part828) (combine (combine part829 part830) (combine part831 part832))) (combine
    part833 part834))) (combine part835 (combine (combine part836 part837) part838))) (combine (combine
    (combine (combine (combine (combine part839 part840) (combine part841 part842)) (combine (combine
    part843 part844) (combine part845 part846))) (combine (combine (combine part847 part848) part849)
    (combine part850 part851))) (combine (combine part852 part853) part854)) (combine (combine (combine
    part855 part856) part857) part858)))))) (combine (combine (combine (combine (combine part859 part860)
    (combine part861 part862)) (combine (combine part863 (combine part864 part865)) part866)) (combine
    part867 part868)) (combine (combine (combine (combine (combine (combine part869 part870) part871)
    (combine (combine (combine part872 part873) part874) part875)) (combine part876 part877)) (combine
    (combine (combine part878 part879) part880) part881)) (combine part882 part883)))) (combine (combine
    (combine part884 (combine (combine (combine part885 part886) (combine (combine part887 part888)
    part889)) part890)) part891) (combine (combine (combine (combine part892 part893) part894) part895)
    (combine (combine part896 part897) part898))))) (combine part899 (combine (combine part900 part901)
    part902))) part903) part904) part905)

end Segments.Subdivision
