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

private def plan84 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part84 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (leftThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan84
  decide +kernel

private def plan85 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b l l) (b (b (b (b l (b l l))
  l) (b (b (b l l) (b l l)) (b l (b l l)))) l)))

theorem part85 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan85
  decide +kernel

private def plan86 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b l
  l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) l))) (b (b (b l (b l
  l)) l) (b (b (b l l) (b l l)) (b l (b l l))))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) (b (b l l) l)) (b (b l l) (b l l))))))

theorem part86 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan86
  decide +kernel

private def plan87 : Plan :=
  (b l (b (b l (b (b l (b (b (b (b l l) l) (b (b l l) (b l l))) l)) l)) l))

theorem part87 : tree ThreeTest.pass ThreeTest.direction 30 (rightThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start)))))))) = true := by
  apply tree_of_confirm plan87
  decide +kernel

private def plan88 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b (b l l) l)) (b (b l l) (b l l))))) (b (b (b (b (b (b (b l
  l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l
  l) (b l l)) (b (b l (b l l)) (b l l))))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b l l) (b l
  l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) l))))))

theorem part88 : tree ThreeTest.pass ThreeTest.direction 29 (leftThree (leftThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan88
  decide +kernel

end D3
end Segments.Subdivision
