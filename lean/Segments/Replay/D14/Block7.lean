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

private def plan40 : Plan :=
  (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l (b
  (b l l) l)) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l))) (b (b
  (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b (b (b l (b (b l l) (b l l))) (b l l)) (b (b (b
  (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))))
  (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))))))))

theorem part40 : tree (primary 13) direction 23 (L (L (L (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan40
  decide +kernel

private def plan41 : Plan :=
  (b l (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l
  l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l l)))))

theorem part41 : tree (primary 13) direction 23 (R (L (L (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan41
  decide +kernel

private def plan42 : Plan :=
  (b (b (b (b (b l (b l l)) l) (b (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) l) (b (b (b (b
  (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b l (b l l)))) l)) l) (b
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b l (b l
  l)) l) (b (b (b l l) (b l l)) l))) (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b l (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b l (b (b l (b l l)) l))) (b (b (b (b (b l l) (b
  l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) l) (b (b (b (b l l) l) (b (b l l) l)) (b l (b l l)))))) l))

theorem part42 : tree (primary 13) direction 24 (R (L (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan42
  decide +kernel

private def plan43 : Plan :=
  (b (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b l (b (b l l) l)))

theorem part43 : tree (primary 13) direction 24 (L (R (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan43
  decide +kernel

private def plan44 : Plan :=
  (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) l)) (b l l))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b
  l (b (b l (b l l)) l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  l)))

theorem part44 : tree (primary 13) direction 23 (L (R (R (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan44
  decide +kernel

end D14
end Segments.Subdivision
