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

private def plan15 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b l (b l l)) l)))) (b (b (b l (b l l)) l) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))))

theorem part15 : tree ThreeTest.pass ThreeTest.direction 32 (leftThree (rightThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start)))))) = true := by
  apply tree_of_confirm plan15
  decide +kernel

private def plan16 : Plan :=
  (b (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l))) (b (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b (b (b l l)
  (b l l)) (b l (b l l)))) (b (b l l) (b l l)))))

theorem part16 : tree ThreeTest.pass ThreeTest.direction 30 (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start)))))))) = true := by
  apply tree_of_confirm plan16
  decide +kernel

private def plan17 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b l l)
  l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l
  l)) (b l (b l l)))))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l))))))

theorem part17 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (leftThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan17
  decide +kernel

private def plan18 : Plan :=
  (b (b (b (b l l) (b (b l (b l l)) l)) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l l) l) (b (b (b l l) (b l l)) (b l (b l
  l))))))

theorem part18 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (leftThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan18
  decide +kernel

private def plan19 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l (b l l)) l)
  (b (b (b l l) (b l l)) (b l (b l l)))) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b l
  (b l l)))))))

theorem part19 : tree ThreeTest.pass ThreeTest.direction 26 (leftThree (leftThree (rightThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))))) = true := by
  apply tree_of_confirm plan19
  decide +kernel

end D3
end Segments.Subdivision
