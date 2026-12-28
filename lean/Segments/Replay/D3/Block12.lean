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

private def plan45 : Plan :=
  (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b (b (b
  l l) l) (b (b l l) (b l l))) (b l (b (b l l) l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))

theorem part45 : tree ThreeTest.pass ThreeTest.direction 30 (rightThree (rightThree (rightThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))) = true := by
  apply tree_of_confirm plan45
  decide +kernel

private def plan46 : Plan :=
  (b (b (b l l) (b (b (b l l) (b l l)) (b l (b l l)))) (b l (b (b l (b l l)) l)))

theorem part46 : tree ThreeTest.pass ThreeTest.direction 32 (leftThree (leftThree (leftThree (rightThree (leftThree (leftThree ThreeTest.start)))))) = true := by
  apply tree_of_confirm plan46
  decide +kernel

private def plan47 : Plan :=
  (b (b (b (b l l) (b (b (b l l) (b l l)) (b l (b l l)))) (b (b l l) (b (b l (b l l)) (b l (b l l))))) (b
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b (b l (b l l)) (b l (b l l)))))))) (b (b (b (b l l) (b l l)) (b (b l l) (b l (b l
  l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b (b l (b l l)) (b l (b l l))))
  (b (b l l) (b (b l (b l l)) (b l l))))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b l l))))))))

theorem part47 : tree ThreeTest.pass ThreeTest.direction 31 (leftThree (rightThree (leftThree (leftThree (rightThree (leftThree (leftThree ThreeTest.start))))))) = true := by
  apply tree_of_confirm plan47
  decide +kernel

private def plan48 : Plan :=
  (b (b (b (b l l) (b (b l (b l l)) (b l l))) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l)))) (b (b (b l l) l) (b (b l l) l))))

theorem part48 : tree ThreeTest.pass ThreeTest.direction 31 (rightThree (rightThree (leftThree (leftThree (rightThree (leftThree (leftThree ThreeTest.start))))))) = true := by
  apply tree_of_confirm plan48
  decide +kernel

private def plan49 : Plan :=
  (b l (b (b (b (b l l) l) (b (b (b l l) (b l l)) (b l l))) (b l (b l l))))

theorem part49 : tree ThreeTest.pass ThreeTest.direction 33 (rightThree (leftThree (rightThree (leftThree (leftThree ThreeTest.start))))) = true := by
  apply tree_of_confirm plan49
  decide +kernel

private def plan50 : Plan :=
  (b (b (b (b (b (b l (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l (b l l))) (b (b l l) (b (b l
  l) (b l (b l l))))))) (b (b (b (b l l) (b (b l l) l)) (b l l)) (b (b (b (b l l) l) (b (b l (b (b l l)
  (b l l))) (b l (b (b l l) (b l l))))) (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))))))))

theorem part50 : tree ThreeTest.pass ThreeTest.direction 28 (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan50
  decide +kernel

end D3
end Segments.Subdivision
