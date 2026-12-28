-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D11

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan100 : Plan :=
  (b (b (b (b (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) l)))) (b l (b (b l l) l))) (b (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b l l) (b l l)) l) (b
  (b l l) l))) (b (b (b (b l l) (b l l)) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b l l)) (b l l)) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b l l))))) (b (b (b (b (b (b l l)
  l) l) (b (b l l) l)) (b l l)) (b (b (b (b l l) l) (b (b l l) l)) (b l l))))

theorem part100 : tree (primary 10) direction 37 (R (L (L (L (L start))))) = true := by
  apply tree_of_quick plan100
  decide +kernel

private def plan101 : Plan :=
  (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))))

theorem part101 : tree (primary 10) direction 38 (R (L (L (L start)))) = true := by
  apply tree_of_quick plan101
  decide +kernel

private def plan102 : Plan :=
  (b (b (b (b (b (b l l) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))
  (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) l)))) (b
  (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b l l))) (b (b (b (b l l) l) l) l))) (b (b (b (b (b l l)
  l) (b (b (b (b l l) l) l) l)) l) l)) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)) l))

theorem part102 : tree (primary 10) direction 39 (R (L (L start))) = true := by
  apply tree_of_quick plan102
  decide +kernel

private def plan103 : Plan :=
  l

theorem part103 : tree (primary 10) direction 40 (R (L start)) = true := by
  apply tree_of_quick plan103
  decide +kernel

private def plan104 : Plan :=
  l

theorem part104 : tree (primary 10) direction 41 (R start) = true := by
  apply tree_of_quick plan104
  decide +kernel

end D11
end Segments.Subdivision
