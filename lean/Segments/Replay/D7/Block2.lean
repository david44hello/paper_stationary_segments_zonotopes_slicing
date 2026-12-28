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

private def plan14 : Plan :=
  (b (b (b (b (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b
  l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l (b l
  l))))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)))) (b (b l l) (b (b (b l l) (b l l)) l))) (b (b
  (b (b (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) (b (b l l) (b l l))) (b (b (b
  (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l
  l)) l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l
  l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))))))) (b (b (b (b
  l l) (b (b (b l l) (b l l)) l)) (b l (b l l))) (b (b (b (b (b l l) (b (b l (b l l)) l)) (b l (b l l)))
  (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l)))) (b
  (b l l) (b l l)))))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)))

theorem part14 : tree (primary 6) direction 23 (R (L (L (R (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan14
  decide +kernel

private def plan15 : Plan :=
  l

theorem part15 : tree (primary 6) direction 24 (R (L (R (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan15
  decide +kernel

private def plan16 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b
  l l)) (b l (b l l))))) (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b (b (b
  l l) (b l l)) l)) (b l (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l l) (b l
  l))) (b l (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b l (b l l))
  l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))))

theorem part16 : tree (primary 6) direction 21 (L (L (L (L (R (R (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan16
  decide +kernel

private def plan17 : Plan :=
  (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) (b l l))) (b l
  (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b l (b (b l l) (b l l))))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part17 : tree (primary 6) direction 21 (R (L (L (L (R (R (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan17
  decide +kernel

private def plan18 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) l) (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) (b (b l l) (b l
  l)))) (b (b l l) (b l l))) (b (b (b (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l))))
  (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))) (b (b l l) (b (b (b l l) (b l l)) l)))) (b (b l l) (b (b l (b l l)) l))) (b (b (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l)
  (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) l) (b (b l l)
  (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b (b l (b l l)) l)) (b l (b l l))) (b (b (b (b (b l l) (b
  l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l)))))) (b (b (b l (b l l)) l) (b
  (b (b l l) (b l l)) l))))

theorem part18 : tree (primary 6) direction 22 (R (L (L (R (R (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan18
  decide +kernel

private def plan19 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l)
  (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b
  l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) (b l l))) (b l (b (b l l)
  l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))))

theorem part19 : tree (primary 6) direction 22 (L (R (L (R (R (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan19
  decide +kernel

end D7
end Segments.Subdivision
