-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D10

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan80 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l))))) (b (b (b l l) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b (b l l) l) (b l
  l))) (b (b (b l l) (b l l)) l)))) (b (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l
  l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b l l) l) l))) (b (b (b (b (b l l) l) l) l) l)) (b
  (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) l) (b (b (b l (b (b l l) (b l l))) (b l
  (b (b l l) (b l l)))) l)) l))

theorem part80 : tree (primary 9) direction 39 (R (L (L start))) = true := by
  apply tree_of_quick plan80
  decide +kernel

private def plan81 : Plan :=
  l

theorem part81 : tree (primary 9) direction 40 (R (L start)) = true := by
  apply tree_of_quick plan81
  decide +kernel

private def plan82 : Plan :=
  l

theorem part82 : tree (primary 9) direction 41 (R start) = true := by
  apply tree_of_quick plan82
  decide +kernel

end D10
end Segments.Subdivision
