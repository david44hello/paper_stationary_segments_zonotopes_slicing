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

private def plan26 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b
  (b (b l l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b l l) (b (b l l) (b l l)))))))

theorem part26 : tree ThreeTest.pass ThreeTest.direction 26 (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))))) = true := by
  apply tree_of_confirm plan26
  decide +kernel

private def plan27 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b l l) l) (b (b (b l l) (b l l)) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b (b
  l (b l l)) (b l l))) (b (b l l) (b l l)))))

theorem part27 : tree ThreeTest.pass ThreeTest.direction 26 (leftThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))))) = true := by
  apply tree_of_confirm plan27
  decide +kernel

private def plan28 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l l) l) (b (b l l) (b l l))))
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l))))))

theorem part28 : tree ThreeTest.pass ThreeTest.direction 26 (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))))) = true := by
  apply tree_of_confirm plan28
  decide +kernel

private def plan29 : Plan :=
  (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l
  (b l l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l
  l) l) (b (b l l) (b l l))) (b l (b l l)))))

theorem part29 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (rightThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan29
  decide +kernel

end D3
end Segments.Subdivision
