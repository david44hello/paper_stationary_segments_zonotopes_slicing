-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D7

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan87 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b (b (b l l)
  l) (b (b l l) (b l l))) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b
  l l) l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b l l) (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b l l) (b l l)))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))))))

theorem part87 : tree (primary 6) direction 27 (R (R (R (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan87
  decide +kernel

private def plan88 : Plan :=
  l

theorem part88 : tree (primary 6) direction 30 (L (R (L (L (L (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan88
  decide +kernel

private def plan89 : Plan :=
  (b (b (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) l)))) (b l (b (b l l) l))) (b (b (b (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b
  l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l))))))) (b (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b
  l (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))))))))

theorem part89 : tree (primary 6) direction 29 (L (R (R (L (L (L (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan89
  decide +kernel

private def plan90 : Plan :=
  (b (b (b l l) l) (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b
  l (b l l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) l)))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b l l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))))))

theorem part90 : tree (primary 6) direction 29 (R (R (R (L (L (L (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan90
  decide +kernel

private def plan91 : Plan :=
  (b (b l (b (b (b (b l (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b l l) (b (b (b l l) (b l l)) l)) (b l
  (b l l))) (b (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) (b (b l l) (b l l))) (b (b (b (b
  (b l l) l) (b l l)) (b l (b l l))) (b (b l l) (b l l)))) (b (b l l) (b (b (b l l) (b l l)) l)))) (b (b
  l l) (b (b l (b l l)) l)))) l)) l)

theorem part91 : tree (primary 6) direction 29 (L (L (L (R (L (L (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan91
  decide +kernel

private def plan92 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b (b (b l
  l) (b l l)) l)) (b l (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))) (b (b l l) (b (b (b l l) (b l l)) l)))))

theorem part92 : tree (primary 6) direction 25 (L (L (L (L (R (L (L (R (L (L (R (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan92
  decide +kernel

private def plan93 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part93 : tree (primary 6) direction 25 (R (L (L (L (R (L (L (R (L (L (R (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan93
  decide +kernel

private def plan94 : Plan :=
  (b (b (b (b l l) (b (b l (b l l)) l)) l) (b (b (b (b (b l l) (b (b (b l l) (b l l)) l)) (b l (b l l)))
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l
  l) (b (b (b l l) (b l l)) l)))) (b (b l l) (b (b l (b l l)) l))))

theorem part94 : tree (primary 6) direction 26 (R (L (L (R (L (L (R (L (L (R (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan94
  decide +kernel

end D7
end Segments.Subdivision
