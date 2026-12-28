-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D14

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan72 : Plan :=
  (b (b (b l (b (b (b l l) (b (b (b l l) (b l l)) l)) (b l (b l l)))) l) (b (b (b (b (b (b (b l l) (b l
  l)) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) l))) (b (b l l) (b l l))))

theorem part72 : tree (primary 13) direction 34 (R (R (L (L (L (L (L (L start)))))))) = true := by
  apply tree_of_quick plan72
  decide +kernel

private def plan73 : Plan :=
  l

theorem part73 : tree (primary 13) direction 36 (R (L (L (L (L (L start)))))) = true := by
  apply tree_of_quick plan73
  decide +kernel

private def plan74 : Plan :=
  (b (b (b (b (b l (b (b l (b l l)) l)) l) (b (b (b (b l l) (b l l)) (b (b l l) l)) (b (b l l) l))) (b (b
  l l) (b (b l l) (b l l)))) (b (b (b l l) l) (b (b l l) l)))

theorem part74 : tree (primary 13) direction 37 (R (L (L (L (L start))))) = true := by
  apply tree_of_quick plan74
  decide +kernel

private def plan75 : Plan :=
  (b l (b (b l l) (b l l)))

theorem part75 : tree (primary 13) direction 38 (R (L (L (L start)))) = true := by
  apply tree_of_quick plan75
  decide +kernel

private def plan76 : Plan :=
  (b (b (b (b (b l (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b l l) l) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b (b (b l l) l) (b l l))) (b l l)) l)) (b (b (b l (b (b l l) (b l l))) (b l (b
  (b l l) (b l l)))) l))

theorem part76 : tree (primary 13) direction 39 (R (L (L start))) = true := by
  apply tree_of_quick plan76
  decide +kernel

private def plan77 : Plan :=
  l

theorem part77 : tree (primary 13) direction 40 (R (L start)) = true := by
  apply tree_of_quick plan77
  decide +kernel

private def plan78 : Plan :=
  l

theorem part78 : tree (primary 13) direction 41 (R start) = true := by
  apply tree_of_quick plan78
  decide +kernel

end D14
end Segments.Subdivision
