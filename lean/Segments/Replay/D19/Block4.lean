-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D19

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan23 : Plan :=
  (b (b (b (b l l) (b (b l l) l)) (b l l)) (b l l))

theorem part23 : tree (primary 18) direction 37 (R (L (L (L (L start))))) = true := by
  apply tree_of_quick plan23
  decide +kernel

private def plan24 : Plan :=
  (b l (b (b l l) (b l l)))

theorem part24 : tree (primary 18) direction 38 (R (L (L (L start)))) = true := by
  apply tree_of_quick plan24
  decide +kernel

private def plan25 : Plan :=
  (b (b (b (b l l) (b l l)) (b (b (b l l) (b l (b l l))) (b l l))) (b l (b (b l l) (b l l))))

theorem part25 : tree (primary 18) direction 39 (R (L (L start))) = true := by
  apply tree_of_quick plan25
  decide +kernel

private def plan26 : Plan :=
  (b (b (b (b l l) l) l) l)

theorem part26 : tree (primary 18) direction 40 (R (L start)) = true := by
  apply tree_of_quick plan26
  decide +kernel

private def plan27 : Plan :=
  l

theorem part27 : tree (primary 18) direction 41 (R start) = true := by
  apply tree_of_quick plan27
  decide +kernel

end D19
end Segments.Subdivision
