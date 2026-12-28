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

private def plan159 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b
  l l) (b l l)) (b l l))))) (b (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l)
  l) (b (b l l) l)) (b (b l l) (b l l))))) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) l) (b l l))))
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b
  (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l))))))

theorem part159 : tree (primary 4) direction 28 (R (R (L (R (L (R (R (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan159
  decide +kernel

private def plan160 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))))))

theorem part160 : tree (primary 4) direction 29 (L (R (R (L (R (R (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan160
  decide +kernel

private def plan161 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part161 : tree (primary 4) direction 29 (R (R (R (L (R (R (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan161
  decide +kernel

private def plan162 : Plan :=
  (b (b (b (b (b l (b l l)) l) (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b (b l l) l))
  (b (b l l) (b l l)))) (b (b l l) (b (b (b l l) (b l l)) (b l (b l l)))))) (b l (b (b l (b l l)) l))) (b
  (b (b (b (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l (b l
  l)) (b l l))) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l))))) (b (b (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l)))
  (b (b (b l l) l) (b (b l l) l))) (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b l (b l l)) l))) (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l l)) (b
  (b (b l l) (b l l)) (b (b l l) (b l l))))))))

theorem part162 : tree (primary 4) direction 32 (R (R (R (R (L (L (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan162
  decide +kernel

private def plan163 : Plan :=
  (b l (b (b l (b (b (b (b l (b l l)) l) (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b (b l l) l)
  (b (b l l) l)) (b (b l l) (b l l)))) (b (b l l) (b (b (b l l) (b l l)) (b l (b l l)))))) (b l (b (b l
  (b l l)) (b l (b l l)))))) (b l (b (b l (b l l)) l))))

theorem part163 : tree (primary 4) direction 36 (R (L (L (L (L (L start)))))) = true := by
  apply tree_of_quick plan163
  decide +kernel

private def plan164 : Plan :=
  (b (b l (b (b l (b (b l (b l l)) (b l (b l l)))) (b l (b (b l (b l l)) (b l (b l l)))))) (b l (b (b l
  (b (b l (b l l)) (b l (b (b l l) (b l l))))) (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l
  l))))))))

theorem part164 : tree (primary 4) direction 32 (L (L (L (L (L (R (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan164
  decide +kernel

private def plan165 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))))) (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) l) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))))))

theorem part165 : tree (primary 4) direction 28 (L (L (L (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan165
  decide +kernel

end D5
end Segments.Subdivision
