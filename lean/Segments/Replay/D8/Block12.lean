-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D8

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan90 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l))))
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) l) (b (b l l) (b l l))) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  l) (b (b l l) (b l l))))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))))))

theorem part90 : tree (primary 7) direction 27 (L (R (R (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan90
  decide +kernel

private def plan91 : Plan :=
  (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))))))

theorem part91 : tree (primary 7) direction 27 (R (R (R (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan91
  decide +kernel

private def plan92 : Plan :=
  (b l (b (b (b (b l (b (b l (b (b l l) l)) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l)
  (b l l)) (b (b l (b (b l l) l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) l)) (b l l))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b l l)))))) (b (b (b l (b (b l l) (b l l))) (b l
  (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))))) (b (b l l) (b (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l)
  l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part92 : tree (primary 7) direction 31 (R (L (L (L (R (L (L (L (L (L (L start))))))))))) = true := by
  apply tree_of_quick plan92
  decide +kernel

private def plan93 : Plan :=
  (b (b l (b (b (b (b l (b l l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b (b l (b l l)) l) (b (b (b l
  l) (b l l)) l)) (b (b l l) (b l l)))) (b l (b l l)))) l)) l)

theorem part93 : tree (primary 7) direction 29 (L (L (L (R (L (L (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan93
  decide +kernel

private def plan94 : Plan :=
  (b (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b l l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))))) (b (b (b l (b l l)) l) (b (b (b l l) (b (b (b l l) (b l l)) l)) (b l (b l
  l))))) (b (b (b (b (b (b l l) (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  l (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) l) (b (b (b l
  l) l) (b l l))) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b l (b l l))
  l) (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) (b l (b l l)))))

theorem part94 : tree (primary 7) direction 27 (L (L (R (L (L (R (L (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan94
  decide +kernel

private def plan95 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l
  l) (b l l)) (b l (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))))))

theorem part95 : tree (primary 7) direction 27 (R (L (R (L (L (R (L (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan95
  decide +kernel

private def plan96 : Plan :=
  (b (b l l) (b (b (b (b (b l l) (b l l)) l) (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b l l) (b l l)))) (b l (b l l))))

theorem part96 : tree (primary 7) direction 28 (R (R (L (L (R (L (L (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan96
  decide +kernel

private def plan97 : Plan :=
  l

theorem part97 : tree (primary 7) direction 30 (R (L (R (L (L (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan97
  decide +kernel

end D8
end Segments.Subdivision
