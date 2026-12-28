-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D5

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan230 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  l l)) (b (b (b (b l l) l) (b (b l l) l)) (b l l)))))

theorem part230 : tree (primary 4) direction 31 (R (R (R (R (R (L (R (L (L (L (L start))))))))))) = true := by
  apply tree_of_quick plan230
  decide +kernel

private def plan231 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b l l) (b (b l l) l))) (b (b
  (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l l) l) (b (b l
  l) (b l l))))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b l l) (b l l)) (b (b (b l l) (b l l)) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b
  l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b l l)) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) (b l l)) (b (b (b
  l l) (b l l)) (b l (b l l)))))))

theorem part231 : tree (primary 4) direction 33 (L (L (L (R (R (L (L (L (L start))))))))) = true := by
  apply tree_of_quick plan231
  decide +kernel

private def plan232 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l l) (b l l))
  (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b (b l l) (b l l)) (b
  l l)) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part232 : tree (primary 4) direction 31 (L (L (R (L (L (R (R (L (L (L (L start))))))))))) = true := by
  apply tree_of_quick plan232
  decide +kernel

private def plan233 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b (b l
  l) (b l l)) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part233 : tree (primary 4) direction 31 (R (L (R (L (L (R (R (L (L (L (L start))))))))))) = true := by
  apply tree_of_quick plan233
  decide +kernel

private def plan234 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b (b l l) l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part234 : tree (primary 4) direction 32 (R (R (L (L (R (R (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan234
  decide +kernel

private def plan235 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b l l) (b l
  l)))) (b (b l l) (b (b l (b l l)) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b (b l l) (b l l)) (b
  l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) (b l l)) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))))) (b (b (b (b l l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l (b
  l l)) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))))))

theorem part235 : tree (primary 4) direction 34 (R (L (R (R (L (L (L (L start)))))))) = true := by
  apply tree_of_quick plan235
  decide +kernel

private def plan236 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part236 : tree (primary 4) direction 31 (L (L (L (L (R (R (R (L (L (L (L start))))))))))) = true := by
  apply tree_of_quick plan236
  decide +kernel

end D5
end Segments.Subdivision
