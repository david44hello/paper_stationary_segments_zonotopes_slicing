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

private def plan10 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b l (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part10 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (rightThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan10
  decide +kernel

private def plan11 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b l l)
  (b l l)) (b (b (b l l) (b (b l l) (b l l))) (b l (b (b l l) l)))) (b (b (b l l) (b l l)) (b (b l (b l
  l)) (b l l))))) (b (b (b l (b (b l l) l)) l) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) l) (b (b l l) (b l l))))))

theorem part11 : tree ThreeTest.pass ThreeTest.direction 29 (leftThree (rightThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan11
  decide +kernel

private def plan12 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part12 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (leftThree (rightThree (rightThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan12
  decide +kernel

private def plan13 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l (b l l)) (b l (b l l)))))))

theorem part13 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (leftThree (rightThree (rightThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan13
  decide +kernel

private def plan14 : Plan :=
  (b (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b l l) (b (b l l) (b l l))) (b l (b l
  l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l (b l l)) (b l (b l l)))) (b (b (b l l) (b l l)) (b (b l (b l
  l)) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part14 : tree ThreeTest.pass ThreeTest.direction 28 (rightThree (rightThree (rightThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan14
  decide +kernel

end D3
end Segments.Subdivision
