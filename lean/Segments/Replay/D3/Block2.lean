-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.GuideThree

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D3

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan5 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l (b l l)) l)
  (b (b (b l l) (b l l)) (b l (b l l)))) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b l
  (b l l)))))))

theorem part5 : tree ThreeTest.pass ThreeTest.direction 30 (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start)))))))) = true := by
  apply tree_of_confirm plan5
  decide +kernel

private def plan6 : Plan :=
  (b (b l (b (b (b (b l (b (b l l) l)) l) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b l l))))) (b l (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l
  l))))))) (b l l))

theorem part6 : tree ThreeTest.pass ThreeTest.direction 31 (leftThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))) = true := by
  apply tree_of_confirm plan6
  decide +kernel

private def plan7 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l (b l l)))))) (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l (b
  l l)) (b l (b l l))) (b (b (b l l) (b l (b l l))) (b (b l (b l l)) (b (b l l) (b l l))))) (b (b (b l (b
  l l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l))))))))

theorem part7 : tree ThreeTest.pass ThreeTest.direction 29 (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan7
  decide +kernel

private def plan8 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b (b l l) (b l (b l l)))) (b (b l l)
  (b (b l (b l l)) (b l (b l l)))))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b (b l
  (b l l)) (b l (b l l)))) (b (b l l) (b l l)))))

theorem part8 : tree ThreeTest.pass ThreeTest.direction 28 (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan8
  decide +kernel

private def plan9 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part9 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (rightThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan9
  decide +kernel

end D3
end Segments.Subdivision
