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

private def plan94 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b (b l l) l)) l) (b (b (b (b l l) (b l l)) (b l l)) (b l (b l l)))) l) (b
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) l))) (b l (b (b l (b l l)) l))))
  l) (b (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b (b l l) l) l) (b (b l l) (b l l)))) (b (b (b
  l l) (b l l)) (b (b l (b l l)) (b l l)))) (b l (b (b l (b (b l l) l)) l))))

theorem part94 : tree ThreeTest.pass ThreeTest.direction 32 (rightThree (rightThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start)))))) = true := by
  apply tree_of_confirm plan94
  decide +kernel

private def plan95 : Plan :=
  (b l l)

theorem part95 : tree ThreeTest.pass ThreeTest.direction 34 (rightThree (rightThree (rightThree (leftThree ThreeTest.start)))) = true := by
  apply tree_of_confirm plan95
  decide +kernel

private def plan96 : Plan :=
  (b (b (b (b l l) (b (b (b (b l (b l l)) l) (b (b (b l l) (b (b l l) l)) (b l l))) (b l (b l l)))) (b l
  l)) (b (b (b (b (b (b (b (b l l) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b l l) (b (b l l) l)))
  (b (b (b (b (b l l) (b (b l l) (b l l))) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) l) (b (b (b l
  l) (b l l)) (b l l)))) (b (b (b l (b l l)) (b l l)) (b (b (b l l) (b (b l l) (b l l))) (b (b l l) (b (b
  l l) l)))))) (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l (b l l)) (b l l))) (b l (b (b l l)
  l))))) (b (b (b l (b l l)) l) (b (b (b (b l l) l) (b (b l l) l)) l))) (b (b (b l (b (b l l) (b l l)))
  (b l l)) (b (b (b (b (b l l) l) (b l l)) l) (b (b (b l l) (b l l)) l)))))

theorem part96 : tree ThreeTest.pass ThreeTest.direction 37 (rightThree ThreeTest.start) = true := by
  apply tree_of_confirm plan96
  decide +kernel

end D3
end Segments.Subdivision
