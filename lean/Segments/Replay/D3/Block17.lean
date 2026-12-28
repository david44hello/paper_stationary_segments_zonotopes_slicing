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

private def plan66 : Plan :=
  (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l
  l)) (b (b l (b l l)) (b l (b l l)))) (b (b (b l l) (b l l)) (b (b l (b l l)) (b l (b l l)))))) (b (b (b
  (b l (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b l (b l l)) (b l l)) (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))))) (b (b (b (b l l) (b (b l l)
  l)) (b (b l (b l l)) (b l (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part66 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (rightThree (leftThree (leftThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan66
  decide +kernel

private def plan67 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l)
  (b (b l l) l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))))

theorem part67 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (leftThree (rightThree (leftThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan67
  decide +kernel

private def plan68 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) l) (b (b l l)
  l))) (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))))

theorem part68 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (leftThree (rightThree (leftThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan68
  decide +kernel

private def plan69 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l)
  (b (b l l) l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))))

theorem part69 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (rightThree (rightThree (leftThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan69
  decide +kernel

end D3
end Segments.Subdivision
