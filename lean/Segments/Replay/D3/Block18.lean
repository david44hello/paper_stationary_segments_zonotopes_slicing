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

private def plan70 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) (b l l)) (b (b
  l l) (b l l)))) (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b l l)))))

theorem part70 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (rightThree (rightThree (leftThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan70
  decide +kernel

private def plan71 : Plan :=
  (b (b (b (b l l) (b l l)) (b (b (b l l) (b (b l l) (b l l))) (b l (b (b l l) l)))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l))))

theorem part71 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (leftThree (leftThree (rightThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan71
  decide +kernel

private def plan72 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b (b l l) (b (b l l) (b l l))) (b l (b l l)))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b l l) l) (b (b l l) (b
  l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b l (b (b l l) l)) (b l l))
  (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b (b l l) (b l l)) (b l (b l
  l)))))))

theorem part72 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (leftThree (leftThree (rightThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan72
  decide +kernel

private def plan73 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b l (b (b
  l l) l)) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b l (b l l)) (b l (b l l)))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  l l) (b (b l l) (b l l)))))))

theorem part73 : tree ThreeTest.pass ThreeTest.direction 28 (rightThree (leftThree (rightThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan73
  decide +kernel

private def plan74 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l)
  (b (b l l) l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))))

theorem part74 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (leftThree (rightThree (rightThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan74
  decide +kernel

end D3
end Segments.Subdivision
