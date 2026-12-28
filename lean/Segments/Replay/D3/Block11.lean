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

private def plan41 : Plan :=
  (b (b (b (b (b (b l (b l l)) (b (b l l) (b l l))) (b (b l (b l l)) (b (b l l) (b l l)))) (b (b (b (b l
  l) (b l l)) (b l (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b (b l (b l l)) (b (b l l) (b
  l l))) (b (b l l) (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b
  l l) (b l l)))))) (b (b (b (b (b l (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b
  l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part41 : tree ThreeTest.pass ThreeTest.direction 28 (leftThree (rightThree (rightThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan41
  decide +kernel

private def plan42 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b l
  l) (b (b l l) l)))) (b (b (b l l) (b l l)) (b (b (b l l) (b l l)) (b l l)))) (b (b (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b l l) (b (b l l) l)) (b (b l l) (b l
  l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))))))

theorem part42 : tree ThreeTest.pass ThreeTest.direction 28 (rightThree (rightThree (rightThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan42
  decide +kernel

private def plan43 : Plan :=
  (b (b (b (b l (b (b l l) l)) l) (b (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l))) (b l (b (b l l) (b
  l l))))) l)

theorem part43 : tree ThreeTest.pass ThreeTest.direction 31 (leftThree (rightThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start))))))) = true := by
  apply tree_of_confirm plan43
  decide +kernel

private def plan44 : Plan :=
  (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l)))) (b (b
  (b (b (b (b l (b l l)) (b l l)) (b (b l l) (b (b l l) l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b (b l l) (b l l)) (b l (b l l)))) (b (b (b l l) (b l (b l l))) (b (b l
  l) (b l l))))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l
  l)) (b (b (b l l) l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part44 : tree ThreeTest.pass ThreeTest.direction 30 (leftThree (rightThree (rightThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))) = true := by
  apply tree_of_confirm plan44
  decide +kernel

end D3
end Segments.Subdivision
