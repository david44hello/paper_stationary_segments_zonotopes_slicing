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

private def plan89 : Plan :=
  (b (b (b (b (b l (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l)))))

theorem part89 : tree ThreeTest.pass ThreeTest.direction 29 (rightThree (leftThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan89
  decide +kernel

private def plan90 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b l (b (b l (b (b l
  l) l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b (b l l) (b l l)) (b l l)) (b l (b (b l l) l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))))) (b l (b (b l (b (b l (b l l)) l)) l)))

theorem part90 : tree ThreeTest.pass ThreeTest.direction 29 (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan90
  decide +kernel

private def plan91 : Plan :=
  (b (b (b (b (b (b l l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b l l) (b (b l l) l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b (b l l)
  (b l l))))) (b (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b l l)) (b
  (b (b (b l l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) l) (b (b l l) (b l l))))))

theorem part91 : tree ThreeTest.pass ThreeTest.direction 29 (rightThree (rightThree (rightThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan91
  decide +kernel

private def plan92 : Plan :=
  (b l (b (b l (b (b l l) l)) l))

theorem part92 : tree ThreeTest.pass ThreeTest.direction 32 (rightThree (leftThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start)))))) = true := by
  apply tree_of_confirm plan92
  decide +kernel

private def plan93 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b
  l l) (b l l)))) (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b l l) (b (b l l) l))) (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b l l) (b l l)) (b l
  (b l l))) (b (b (b l l) (b (b l l) l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b (b l l) l)) (b (b l
  l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l))) (b (b l l) (b (b l l) l)))))

theorem part93 : tree ThreeTest.pass ThreeTest.direction 32 (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree ThreeTest.start)))))) = true := by
  apply tree_of_confirm plan93
  decide +kernel

end D3
end Segments.Subdivision
