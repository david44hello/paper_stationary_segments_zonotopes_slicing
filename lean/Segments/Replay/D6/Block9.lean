-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D6

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan65 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b l l) (b
  l l)) (b l l)) (b (b (b l l) (b (b l l) l)) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b l l) (b l
  l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) l))))))

theorem part65 : tree (primary 5) direction 21 (R (L (R (L (R (L (R (L (L (L (L (R (L (L (R (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan65
  decide +kernel

private def plan66 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) l) (b (b (b (b l (b l l)) l)
  (b (b (b l l) (b l l)) (b l (b l l)))) (b (b l l) (b l l))))) (b (b (b (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))))

theorem part66 : tree (primary 5) direction 22 (R (R (L (R (L (R (L (L (L (L (R (L (L (R (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan66
  decide +kernel

private def plan67 : Plan :=
  (b (b (b (b l l) (b l l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l
  l) (b (b (b l l) (b l l)) l)) (b (b l l) (b l l)))) (b (b l l) (b l l)))) (b (b l l) (b l l))))

theorem part67 : tree (primary 5) direction 24 (R (R (L (R (L (L (L (L (R (L (L (R (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan67
  decide +kernel

private def plan68 : Plan :=
  (b l (b (b l (b l l)) l))

theorem part68 : tree (primary 5) direction 26 (R (R (L (L (L (L (R (L (L (R (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan68
  decide +kernel

private def plan69 : Plan :=
  l

theorem part69 : tree (primary 5) direction 28 (R (L (L (L (R (L (L (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan69
  decide +kernel

private def plan70 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b (b l l) (b
  l l)) (b l l)) (b (b (b l l) (b (b l l) l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part70 : tree (primary 5) direction 23 (L (L (L (L (L (L (R (L (L (R (L (L (R (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan70
  decide +kernel

private def plan71 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part71 : tree (primary 5) direction 23 (R (L (L (L (L (L (R (L (L (R (L (L (R (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan71
  decide +kernel

private def plan72 : Plan :=
  (b (b (b (b (b (b (b (b (b (b l l) (b l l)) (b l l)) (b (b l l) (b (b l l) l))) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b (b l l) l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b
  (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))))) (b (b (b (b l l) (b l l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b l l) (b l l))))) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))))

theorem part72 : tree (primary 5) direction 24 (R (L (L (L (L (R (L (L (R (L (L (R (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan72
  decide +kernel

end D6
end Segments.Subdivision
