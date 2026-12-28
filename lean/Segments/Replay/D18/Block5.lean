-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D18

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan28 : Plan :=
  l

theorem part28 : tree (primary 17) direction 36 (R (L (L (L (L (L start)))))) = true := by
  apply tree_of_quick plan28
  decide +kernel

private def plan29 : Plan :=
  (b (b (b (b l l) (b (b l l) l)) (b l l)) (b l l))

theorem part29 : tree (primary 17) direction 37 (R (L (L (L (L start))))) = true := by
  apply tree_of_quick plan29
  decide +kernel

private def plan30 : Plan :=
  (b l (b (b l l) (b l l)))

theorem part30 : tree (primary 17) direction 38 (R (L (L (L start)))) = true := by
  apply tree_of_quick plan30
  decide +kernel

private def plan31 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l (b l l)) (b l (b (b l l) l))) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l))))

theorem part31 : tree (primary 17) direction 39 (R (L (L start))) = true := by
  apply tree_of_quick plan31
  decide +kernel

private def plan32 : Plan :=
  l

theorem part32 : tree (primary 17) direction 40 (R (L start)) = true := by
  apply tree_of_quick plan32
  decide +kernel

private def plan33 : Plan :=
  l

theorem part33 : tree (primary 17) direction 41 (R start) = true := by
  apply tree_of_quick plan33
  decide +kernel

end D18
end Segments.Subdivision
