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

private def plan20 : Plan :=
  (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) (b l
  l))) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b l l) l) (b (b (b l l) (b l l)) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part20 : tree ThreeTest.pass ThreeTest.direction 26 (rightThree (leftThree (rightThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))))) = true := by
  apply tree_of_confirm plan20
  decide +kernel

private def plan21 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b (b (b l l) (b l l)) (b l l))) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part21 : tree ThreeTest.pass ThreeTest.direction 27 (rightThree (rightThree (leftThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))))))) = true := by
  apply tree_of_confirm plan21
  decide +kernel

private def plan22 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b (b l
  l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b l (b l l)) (b
  l (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l (b l l)) (b l l))))) (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b l l)) (b (b (b l l) l) (b (b l
  l) (b l l)))))))

theorem part22 : tree ThreeTest.pass ThreeTest.direction 29 (rightThree (rightThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))))) = true := by
  apply tree_of_confirm plan22
  decide +kernel

end D3
end Segments.Subdivision
