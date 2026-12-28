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

private def plan38 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b (b (b (b l l) (b l (b l l))) (b l l)) (b (b (b l (b l l)) (b l (b l l))) (b l
  (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l (b l l))) (b (b l l)
  (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b (b l l) l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  (b l l)))))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b (b l l) (b
  l l)) (b l (b l l)))) (b (b (b l l) (b l l)) (b (b l (b l l)) (b (b l l) (b l l))))))))

theorem part38 : tree ThreeTest.pass ThreeTest.direction 29 (rightThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan38
  decide +kernel

private def plan39 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b l l) (b l l))) (b (b (b l (b l l)) (b (b l l)
  l)) (b (b l l) (b (b l l) l)))) (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b l l) l) (b (b l l) l)) (b (b
  (b l l) l) (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b l (b l l)))))
  (b (b (b (b l l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b l
  l) (b l l))))))

theorem part39 : tree ThreeTest.pass ThreeTest.direction 28 (leftThree (leftThree (rightThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan39
  decide +kernel

private def plan40 : Plan :=
  (b (b (b (b (b (b l l) (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b l l) (b
  (b l l) l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b (b l (b l l)) (b l l)))
  (b (b (b l l) (b l l)) (b l l))) (b (b (b l (b (b l l) l)) (b l l)) (b (b (b l l) l) (b l (b l l))))))

theorem part40 : tree ThreeTest.pass ThreeTest.direction 28 (rightThree (leftThree (rightThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan40
  decide +kernel

end D3
end Segments.Subdivision
