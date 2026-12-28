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

private def plan34 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b (b l l) (b (b l
  l) (b l l))) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))))
  (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) l) (b (b (b l l) (b (b l l) (b l l))) (b l
  l))))

theorem part34 : tree ThreeTest.pass ThreeTest.direction 29 (leftThree (rightThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan34
  decide +kernel

private def plan35 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b l l))
  (b l l)) (b (b (b l l) (b (b l l) l)) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b l (b l l))))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b l l))) (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) l))))))

theorem part35 : tree ThreeTest.pass ThreeTest.direction 28 (leftThree (rightThree (rightThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan35
  decide +kernel

private def plan36 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) l))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))))

theorem part36 : tree ThreeTest.pass ThreeTest.direction 28 (rightThree (rightThree (rightThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))) = true := by
  apply tree_of_confirm plan36
  decide +kernel

private def plan37 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b (b l (b l l)) (b l l))) (b (b l
  l) (b (b l l) l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l))))) (b (b (b (b (b (b l (b l l)) (b l l)) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l
  l) (b l l)) (b (b l (b l l)) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) (b (b l l) l)) (b (b (b l l) (b l l)) (b l (b l
  l)))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b l l))) (b (b (b (b (b l l) l)
  (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) (b l (b l l))) (b (b l l) (b l (b l l))))))))

theorem part37 : tree ThreeTest.pass ThreeTest.direction 29 (leftThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan37
  decide +kernel

end D3
end Segments.Subdivision
