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

private def plan43 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b (b l l) (b (b l l) (b l l))) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l
  l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))))
  (b (b (b (b l l) (b (b l (b l l)) l)) (b l (b l l))) (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l (b l
  l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l))) (b (b (b l l)
  (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b l l))))))))

theorem part43 : tree (primary 6) direction 21 (L (R (L (R (R (R (R (L (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan43
  decide +kernel

private def plan44 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part44 : tree (primary 6) direction 21 (R (R (L (R (R (R (R (L (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan44
  decide +kernel

private def plan45 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l
  l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l))))) (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part45 : tree (primary 6) direction 22 (L (R (R (R (R (R (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan45
  decide +kernel

private def plan46 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l))))))) (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l)))
  (b l (b (b l l) l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b l l) (b (b l l) (b l l))) (b l (b l
  l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))))

theorem part46 : tree (primary 6) direction 22 (R (R (R (R (R (R (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan46
  decide +kernel

private def plan47 : Plan :=
  (b l l)

theorem part47 : tree (primary 6) direction 27 (L (R (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan47
  decide +kernel

private def plan48 : Plan :=
  (b (b (b (b l (b l l)) l) (b (b (b (b l (b l l)) l) (b (b (b l l) (b (b l (b l l)) l)) (b l (b l l))))
  l)) l)

theorem part48 : tree (primary 6) direction 25 (L (L (R (R (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan48
  decide +kernel

private def plan49 : Plan :=
  (b (b (b (b (b (b (b l l) (b (b l (b l l)) l)) (b l (b l l))) (b (b (b (b (b l l) (b l l)) l) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l)))) (b (b l l) (b l l))) (b (b (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  l) (b (b (b l l) (b l l)) (b l (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) l) (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l))
  l)) (b (b l l) (b l l)))))) (b (b l l) (b (b (b l l) (b l l)) l)))

theorem part49 : tree (primary 6) direction 23 (L (L (R (L (R (R (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan49
  decide +kernel

private def plan50 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b (b l l) (b l l))
  l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part50 : tree (primary 6) direction 21 (L (L (R (L (R (L (R (R (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan50
  decide +kernel

end D7
end Segments.Subdivision
