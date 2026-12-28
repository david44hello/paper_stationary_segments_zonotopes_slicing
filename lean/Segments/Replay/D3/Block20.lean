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

private def plan79 : Plan :=
  (b (b (b (b (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b (b l l) l))
  (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l (b l l))))) (b (b
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b l l) (b (b l l) l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b l l)))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l)))))

theorem part79 : tree ThreeTest.pass ThreeTest.direction 30 (rightThree (rightThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start)))))))) = true := by
  apply tree_of_confirm plan79
  decide +kernel

private def plan80 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l))))
  (b (b (b l l) l) (b (b l l) l))) (b (b (b (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l))) (b (b l l)
  (b l l))) (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l (b l l)))) (b (b (b l l) l)
  (b (b l l) (b l l))))) (b (b (b l (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l)))))

theorem part80 : tree ThreeTest.pass ThreeTest.direction 33 (rightThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))) = true := by
  apply tree_of_confirm plan80
  decide +kernel

private def plan81 : Plan :=
  (b (b l (b (b l (b (b l (b (b l (b (b l l) l)) l)) l)) l)) l)

theorem part81 : tree ThreeTest.pass ThreeTest.direction 35 (leftThree (rightThree (leftThree ThreeTest.start))) = true := by
  apply tree_of_confirm plan81
  decide +kernel

private def plan82 : Plan :=
  (b (b (b (b l (b (b l l) (b l l))) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l
  l))) (b l (b (b l l) l)))) (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l))))) (b l (b (b (b l l) (b (b
  l l) l)) l)))

theorem part82 : tree ThreeTest.pass ThreeTest.direction 29 (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan82
  decide +kernel

private def plan83 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b
  (b l (b l l)) (b l (b l l))))) (b (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l
  l) l) (b (b l l) (b l l))) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l (b l l)) (b l (b
  l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))))))

theorem part83 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (leftThree (rightThree (leftThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan83
  decide +kernel

end D3
end Segments.Subdivision
