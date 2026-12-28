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

private def plan67 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l
  l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l))))))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l
  l)))) (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b l (b (b l l) (b l l))))))))

theorem part67 : tree (primary 8) direction 26 (L (R (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan67
  decide +kernel

private def plan68 : Plan :=
  (b (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l)
  l) (b (b l l) (b l l))) (b l (b l l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l (b (b l l) (b l l))) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) l) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l))))))

theorem part68 : tree (primary 8) direction 24 (L (L (R (R (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan68
  decide +kernel

private def plan69 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))) (b (b l l) (b l l)))) (b l (b l l))) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l))) (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) l) (b
  (b (b l l) (b (b (b l l) (b l l)) l)) (b l (b l l))))))

theorem part69 : tree (primary 8) direction 24 (R (L (R (R (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan69
  decide +kernel

private def plan70 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l (b l l))
  (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) l)))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))) (b (b l l) (b l l))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b l l))) (b (b (b (b l
  l) (b l l)) l) (b (b (b l l) (b l l)) l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))))))

theorem part70 : tree (primary 8) direction 25 (R (R (R (L (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan70
  decide +kernel

private def plan71 : Plan :=
  (b l (b (b (b (b l (b (b l (b l l)) l)) l) (b (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l))
  (b l (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b l l) (b (b l (b l l)) l)))) (b l (b l l)))) l))

theorem part71 : tree (primary 8) direction 28 (R (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan71
  decide +kernel

private def plan72 : Plan :=
  l

theorem part72 : tree (primary 8) direction 32 (R (R (L (L (L (L (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan72
  decide +kernel

private def plan73 : Plan :=
  l

theorem part73 : tree (primary 8) direction 34 (R (L (L (L (L (L (L (L start)))))))) = true := by
  apply tree_of_quick plan73
  decide +kernel

private def plan74 : Plan :=
  (b (b l (b (b l l) l)) l)

theorem part74 : tree (primary 8) direction 30 (L (L (L (L (L (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan74
  decide +kernel

private def plan75 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l))) (b (b (b l l)
  l) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l l)))) (b (b (b (b (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) l)) (b l
  l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))))) (b (b (b (b (b (b
  l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l
  (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l)))))))

theorem part75 : tree (primary 8) direction 27 (L (L (L (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan75
  decide +kernel

private def plan76 : Plan :=
  (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l) l) (b (b l l) (b l
  l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b
  l l)))))))

theorem part76 : tree (primary 8) direction 27 (R (L (L (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan76
  decide +kernel

end D9
end Segments.Subdivision
