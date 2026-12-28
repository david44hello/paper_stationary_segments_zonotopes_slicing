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

private def plan23 : Plan :=
  (b (b (b (b (b l (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b
  (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b l l) l) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))) (b (b l l) (b (b l (b l l)) (b l (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b (b l l) (b l l))) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b (b l (b l l)) l)) (b (b l l) (b l
  l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))))

theorem part23 : tree ThreeTest.pass ThreeTest.direction 31 (rightThree (rightThree (rightThree (leftThree (leftThree (leftThree (leftThree ThreeTest.start))))))) = true := by
  apply tree_of_confirm plan23
  decide +kernel

private def plan24 : Plan :=
  (b (b l (b (b (b (b l (b (b l (b (b l l) (b l l))) l)) l) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b l l) (b (b l l) (b l l))) (b l (b (b
  l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))
  (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) l)))))) (b (b (b l (b
  (b l l) l)) l) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))))))
  (b l (b (b l (b (b l (b l l)) l)) l)))) l)

theorem part24 : tree ThreeTest.pass ThreeTest.direction 33 (leftThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start))))) = true := by
  apply tree_of_confirm plan24
  decide +kernel

private def plan25 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l
  l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l (b l l))))) (b (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part25 : tree ThreeTest.pass ThreeTest.direction 26 (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree (leftThree (rightThree (rightThree (leftThree (leftThree (leftThree ThreeTest.start)))))))))))) = true := by
  apply tree_of_confirm plan25
  decide +kernel

end D3
end Segments.Subdivision
