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

private def plan69 : Plan :=
  (b (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) l) (b (b (b (b
  (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l))))) (b (b (b (b (b
  (b (b l l) l) (b (b l l) (b l l))) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) l) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l)))) (b (b (b (b (b (b
  l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l)
  (b (b (b l l) (b l l)) (b l (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l
  l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))))
  (b (b (b (b l l) (b l l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b (b l (b l l)) l) (b (b (b l l) (b
  l l)) l)) (b (b l l) (b l l)))) (b (b l l) (b l l)))))

theorem part69 : tree (primary 6) direction 23 (R (R (L (L (L (R (L (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan69
  decide +kernel

private def plan70 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part70 : tree (primary 6) direction 23 (L (L (R (L (L (R (L (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan70
  decide +kernel

private def plan71 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b
  (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l))))))
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part71 : tree (primary 6) direction 23 (R (L (R (L (L (R (L (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan71
  decide +kernel

private def plan72 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b (b l l) (b (b l l) l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b
  (b (b (b (b (b l l) (b l l)) (b l l)) (b (b l l) (b (b l l) (b l l)))) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l))))) (b (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part72 : tree (primary 6) direction 23 (L (R (R (L (L (R (L (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan72
  decide +kernel

private def plan73 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part73 : tree (primary 6) direction 23 (R (R (R (L (L (R (L (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan73
  decide +kernel

private def plan74 : Plan :=
  (b (b (b l (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b (b (b l l) (b l l)) l) (b (b (b (b l (b l l))
  l) (b (b (b l l) (b l l)) (b l (b l l)))) (b (b l l) (b l l)))) (b (b l l) (b l l))) (b (b (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b (b
  l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))))) (b (b (b l (b l l)) l) (b (b (b l l) (b (b (b l l) (b l l)) l)) (b l (b l l)))))) (b l (b (b (b
  l l) (b l l)) l))))

theorem part74 : tree (primary 6) direction 26 (R (L (R (L (R (L (L (L (L (R (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan74
  decide +kernel

private def plan75 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l)))))
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part75 : tree (primary 6) direction 24 (L (L (L (R (R (L (R (L (L (L (L (R (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan75
  decide +kernel

end D7
end Segments.Subdivision
