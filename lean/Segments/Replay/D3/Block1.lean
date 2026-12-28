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

private def plan1 : Plan :=
  (b (b (b (b l (b (b l l) l)) l) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l)
  (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l))))) (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b l (b (b (b (b l l) (b l l)) (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b l (b (b l (b (b l l) (b l
  l))) (b l (b l l)))))))

theorem part1 : tree ThreeTest.pass ThreeTest.direction 29 (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan1
  decide +kernel

private def plan2 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l))
  l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l))))) (b (b (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) (b (b l l)
  (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b
  l l) (b l l))))))

theorem part2 : tree ThreeTest.pass ThreeTest.direction 29 (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan2
  decide +kernel

private def plan3 : Plan :=
  (b (b (b l (b (b l (b (b l l) (b l l))) (b l l))) l) (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b l l) l) (b (b (b l l) (b l l)) l))) (b (b (b l (b
  (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l l))))) (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l
  l)) (b (b (b l l) (b l l)) (b l (b l l)))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part3 : tree ThreeTest.pass ThreeTest.direction 30 (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start)))))))) = true := by
  apply tree_of_confirm plan3
  decide +kernel

private def plan4 : Plan :=
  (b (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) (b (b l l) (b l l))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l))
  l) (b (b (b l l) (b l l)) (b l (b l l)))))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))))

theorem part4 : tree ThreeTest.pass ThreeTest.direction 30 (leftThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start)))))))) = true := by
  apply tree_of_confirm plan4
  decide +kernel

end D3
end Segments.Subdivision
