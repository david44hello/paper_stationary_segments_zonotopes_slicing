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

private def plan54 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part54 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (leftThree (leftThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan54
  decide +kernel

private def plan55 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b
  (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l (b l l)) (b l (b l l))))) (b (b (b (b l l) (b l l)) (b (b l (b (b l
  l) (b l l))) (b l (b (b l l) (b l l))))) (b (b (b l (b l l)) (b (b l l) (b l l))) (b (b (b l (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))))

theorem part55 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (leftThree (leftThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan55
  decide +kernel

private def plan56 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part56 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (rightThree (leftThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan56
  decide +kernel

private def plan57 : Plan :=
  (b (b (b (b (b l l) (b l (b l l))) (b (b l (b l l)) (b l (b l l)))) (b (b (b l l) (b l l)) (b (b (b l
  l) (b l l)) (b l (b l l))))) (b (b (b (b l (b l l)) (b (b l (b l l)) (b l l))) (b (b (b l l) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b
  (b l l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))))))

theorem part57 : tree ThreeTest.pass ThreeTest.direction 26 (leftThree (rightThree (rightThree (leftThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start)))))))))))) = true := by
  apply tree_of_confirm plan57
  decide +kernel

end D3
end Segments.Subdivision
