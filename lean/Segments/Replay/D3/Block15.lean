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

private def plan58 : Plan :=
  (b (b (b (b (b l l) (b l (b l l))) (b (b (b l l) l) (b l (b l l)))) (b (b (b l l) (b l l)) (b (b (b l
  l) (b l l)) (b l l)))) (b (b (b (b (b l l) (b l (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b
  l l) l) (b (b l l) (b l l))) (b (b l (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b l
  l)) (b (b l l) (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))))))

theorem part58 : tree ThreeTest.pass ThreeTest.direction 26 (rightThree (rightThree (rightThree (leftThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start)))))))))))) = true := by
  apply tree_of_confirm plan58
  decide +kernel

private def plan59 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) l) (b (b
  l l) l))) (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) l) (b (b
  l l) l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))
  (b (b (b (b (b (b (b l l) (b l l)) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l)))) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part59 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan59
  decide +kernel

private def plan60 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b l l) (b (b l l) l))))

theorem part60 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan60
  decide +kernel

private def plan61 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b
  l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  l) (b (b l l) l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b
  (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) l) (b (b l l) l)))))

theorem part61 : tree ThreeTest.pass ThreeTest.direction 28 (rightThree (rightThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan61
  decide +kernel

end D3
end Segments.Subdivision
