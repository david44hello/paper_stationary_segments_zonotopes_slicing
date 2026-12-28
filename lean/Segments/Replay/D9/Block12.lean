-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D9

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan92 : Plan :=
  (b (b (b (b (b l (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b l l) (b (b l l) l)))) (b (b l l) (b (b l (b l l)) (b l l))))) (b l (b (b l (b (b l l) (b l l)))
  (b l (b (b l l) l))))) (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) l)) (b (b (b l l) (b l l)) (b l l)))) (b
  (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b l l))) (b (b (b l l) l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b l l)))))) (b (b (b l (b (b l (b l l)) (b l l))) (b l (b l l))) (b
  (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b l l)) (b
  (b (b l l) l) (b l l)))) (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l))))))) (b (b (b (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b l
  l)) (b l l))) (b (b l l) (b (b l l) l))) (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l))
  (b l (b l l)))) (b (b (b l l) l) (b (b l l) (b l l))))))

theorem part92 : tree (primary 8) direction 37 (R (L (L (L (L start))))) = true := by
  apply tree_of_quick plan92
  decide +kernel

private def plan93 : Plan :=
  (b l (b (b (b (b l l) l) (b (b l (b (b l l) l)) (b l l))) (b l (b (b l l) (b l l)))))

theorem part93 : tree (primary 8) direction 38 (R (L (L (L start)))) = true := by
  apply tree_of_quick plan93
  decide +kernel

private def plan94 : Plan :=
  (b (b (b (b (b (b (b l (b l l)) (b l (b l l))) (b (b (b (b l (b l l)) (b l (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) (b l (b l l))) (b (b (b l (b l l)) (b l l)) (b (b (b l l)
  (b l l)) (b l l)))))) (b (b (b l (b l l)) (b l (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) l)) (b
  (b l l) l)) (b (b (b l l) l) l)))) (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b l l) (b l
  l))) (b (b (b (b l l) (b l l)) (b l l)) (b (b l l) l))) (b (b (b l (b l l)) (b l l)) l)) (b l l))) (b
  (b (b l l) l) l)) (b (b (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b l
  l) (b l l)) l) (b (b (b l l) (b l l)) l)) l)) l))

theorem part94 : tree (primary 8) direction 39 (R (L (L start))) = true := by
  apply tree_of_quick plan94
  decide +kernel

private def plan95 : Plan :=
  l

theorem part95 : tree (primary 8) direction 40 (R (L start)) = true := by
  apply tree_of_quick plan95
  decide +kernel

private def plan96 : Plan :=
  l

theorem part96 : tree (primary 8) direction 41 (R start) = true := by
  apply tree_of_quick plan96
  decide +kernel

end D9
end Segments.Subdivision
