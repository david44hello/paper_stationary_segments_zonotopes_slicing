-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D16

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan42 : Plan :=
  (b (b (b (b (b l (b l l)) l) (b (b (b (b l l) l) l) (b l l))) (b l (b l l))) (b l l))

theorem part42 : tree (primary 15) direction 37 (R (L (L (L (L start))))) = true := by
  apply tree_of_quick plan42
  decide +kernel

private def plan43 : Plan :=
  (b l (b (b l l) (b l l)))

theorem part43 : tree (primary 15) direction 38 (R (L (L (L start)))) = true := by
  apply tree_of_quick plan43
  decide +kernel

private def plan44 : Plan :=
  (b (b (b (b (b l (b l l)) (b l (b l l))) (b l l)) (b (b (b l (b (b l l) (b l l))) (b (b l l) l)) l)) (b
  (b (b l l) (b l l)) l))

theorem part44 : tree (primary 15) direction 39 (R (L (L start))) = true := by
  apply tree_of_quick plan44
  decide +kernel

private def plan45 : Plan :=
  l

theorem part45 : tree (primary 15) direction 40 (R (L start)) = true := by
  apply tree_of_quick plan45
  decide +kernel

private def plan46 : Plan :=
  l

theorem part46 : tree (primary 15) direction 41 (R start) = true := by
  apply tree_of_quick plan46
  decide +kernel

end D16
end Segments.Subdivision
