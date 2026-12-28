-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D12

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan92 : Plan :=
  (b (b (b (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) l) (b (b l l) l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b
  l l) (b l l))))) (b (b (b (b l l) (b (b l l) (b l l))) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) l) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))) (b l (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)))))

theorem part92 : tree (primary 11) direction 31 (R (R (L (L (R (L (L (L (L (L (L start))))))))))) = true := by
  apply tree_of_quick plan92
  decide +kernel

private def plan93 : Plan :=
  (b (b l l) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b (b (b
  l l) l) (b (b l l) l)) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b
  (b (b l l) l) (b (b (b l l) (b (b l l) l)) (b l l)))))

theorem part93 : tree (primary 11) direction 33 (R (L (R (L (L (L (L (L (L start))))))))) = true := by
  apply tree_of_quick plan93
  decide +kernel

private def plan94 : Plan :=
  (b (b (b l (b (b l (b (b (b l l) (b l l)) (b l (b l l)))) (b l (b l l)))) l) (b (b (b (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b l l) l)))
  (b (b (b (b (b l l) l) (b l l)) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) l)
  l))))

theorem part94 : tree (primary 11) direction 34 (R (R (L (L (L (L (L (L start)))))))) = true := by
  apply tree_of_quick plan94
  decide +kernel

private def plan95 : Plan :=
  (b l (b (b l (b l l)) l))

theorem part95 : tree (primary 11) direction 36 (R (L (L (L (L (L start)))))) = true := by
  apply tree_of_quick plan95
  decide +kernel

private def plan96 : Plan :=
  (b (b (b (b (b l (b (b l (b (b l l) (b l l))) (b l (b l l)))) (b l (b l l))) (b (b (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b l l) (b l l))) (b (b (b l l) l) (b l l))) (b (b (b l l) (b l l)) (b (b
  l l) l)))) (b (b (b l l) l) (b (b (b (b l l) l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) l)
  (b l l)) (b l l)) (b (b (b l l) l) (b l l))))

theorem part96 : tree (primary 11) direction 37 (R (L (L (L (L start))))) = true := by
  apply tree_of_quick plan96
  decide +kernel

private def plan97 : Plan :=
  (b l (b (b l l) (b l l)))

theorem part97 : tree (primary 11) direction 38 (R (L (L (L start)))) = true := by
  apply tree_of_quick plan97
  decide +kernel

private def plan98 : Plan :=
  (b (b (b (b (b (b l l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b (b l l) (b l l))
  (b (b (b l l) (b l l)) (b (b l l) l))))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b (b l l) l) l) (b l
  l)))) (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) l) l) l)) l) l)) (b (b (b (b (b l l) (b l l)) l) (b
  (b (b l l) (b l l)) l)) l))

theorem part98 : tree (primary 11) direction 39 (R (L (L start))) = true := by
  apply tree_of_quick plan98
  decide +kernel

private def plan99 : Plan :=
  l

theorem part99 : tree (primary 11) direction 40 (R (L start)) = true := by
  apply tree_of_quick plan99
  decide +kernel

private def plan100 : Plan :=
  l

theorem part100 : tree (primary 11) direction 41 (R start) = true := by
  apply tree_of_quick plan100
  decide +kernel

end D12
end Segments.Subdivision
