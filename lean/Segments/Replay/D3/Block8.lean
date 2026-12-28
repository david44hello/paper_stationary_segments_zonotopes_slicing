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

private def plan30 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b
  l l) (b l l)) (b (b l l) l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) (b l l)) (b (b (b l l) l) (b l
  l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l))))))

theorem part30 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan30
  decide +kernel

private def plan31 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l
  l) l) (b (b (b l l) (b l l)) (b l l))) (b (b l l) (b (b l l) l))) (b (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))))))

theorem part31 : tree ThreeTest.pass ThreeTest.direction 28 (leftThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan31
  decide +kernel

private def plan32 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part32 : tree ThreeTest.pass ThreeTest.direction 27 (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan32
  decide +kernel

private def plan33 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part33 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (rightThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan33
  decide +kernel

end D3
end Segments.Subdivision
