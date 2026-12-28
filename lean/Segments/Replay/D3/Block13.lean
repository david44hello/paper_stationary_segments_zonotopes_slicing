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

private def plan51 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b (b l l) (b l (b l l))) (b (b l (b l l)) (b l
  (b l l)))) (b (b (b l l) (b l (b l l))) (b (b l (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b l
  l)) (b (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b (b l l) (b (b l (b (b l l) (b l
  l))) (b l (b (b l l) (b l l))))))) (b (b (b (b l l) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))) (b (b (b l (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b (b (b l l) (b l
  l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))))))))

theorem part51 : tree ThreeTest.pass ThreeTest.direction 28 (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan51
  decide +kernel

private def plan52 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b (b l l) l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l)))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))))) (b (b (b (b l l) (b (b
  l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l)))))

theorem part52 : tree ThreeTest.pass ThreeTest.direction 28 (leftThree (rightThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan52
  decide +kernel

private def plan53 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b l l))) (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l
  l) l))) (b (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l))) (b (b (b l l) l) (b (b l l) l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l
  l) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b
  l l)))))

theorem part53 : tree ThreeTest.pass ThreeTest.direction 28 (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan53
  decide +kernel

end D3
end Segments.Subdivision
