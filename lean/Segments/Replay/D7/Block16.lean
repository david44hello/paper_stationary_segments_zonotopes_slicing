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

private def plan109 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) l))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b l l) (b l l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) l))) (b (b (b (b l l) (b l l)) (b l l)) (b (b l l) (b l l)))) (b (b (b (b
  (b l l) l) (b l l)) (b (b l l) l)) (b (b l l) (b l l)))))

theorem part109 : tree (primary 6) direction 29 (R (R (L (R (R (L (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan109
  decide +kernel

private def plan110 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b
  (b l (b (b l l) l)) (b l l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))) (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b (b l l) (b l l)) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))))))

theorem part110 : tree (primary 6) direction 31 (R (R (R (L (R (L (L (L (L (L (L start))))))))))) = true := by
  apply tree_of_quick plan110
  decide +kernel

private def plan111 : Plan :=
  (b (b l (b (b l (b (b (b l l) (b (b (b l l) (b (b (b l l) (b l l)) l)) (b l (b l l)))) (b l (b l l))))
  l)) l)

theorem part111 : tree (primary 6) direction 33 (L (R (R (L (L (L (L (L (L start))))))))) = true := by
  apply tree_of_quick plan111
  decide +kernel

private def plan112 : Plan :=
  (b (b (b (b (b (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b l l)) (b (b l l) (b l l))) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b l l) l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b (b l (b l l)) l)) (b
  l (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b l l) (b (b (b l l) (b l l)) l))))) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b l l) l) (b l l)) (b (b l l) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) l) (b (b l l) l))))))

theorem part112 : tree (primary 6) direction 32 (L (R (R (R (L (L (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan112
  decide +kernel

private def plan113 : Plan :=
  (b (b (b (b l l) (b (b (b l l) (b l l)) (b l (b l l)))) (b l (b l l))) (b (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b
  l l)) (b l l)))))

theorem part113 : tree (primary 6) direction 32 (R (R (R (R (L (L (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan113
  decide +kernel

private def plan114 : Plan :=
  (b l (b (b l (b (b (b l l) (b (b (b l l) (b l l)) (b l (b l l)))) (b l (b l l)))) (b l (b l l))))

theorem part114 : tree (primary 6) direction 36 (R (L (L (L (L (L start)))))) = true := by
  apply tree_of_quick plan114
  decide +kernel

private def plan115 : Plan :=
  (b (b (b (b l (b l l)) (b l l)) (b (b (b (b (b (b l l) (b l l)) (b (b (b l l) (b (b l l) (b l l))) (b l
  (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b l l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b (b (b (b
  l l) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l (b l l)) (b l l)) (b (b (b (b l l)
  l) (b (b l l) (b l l))) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b (b l
  l) (b (b (b (b l (b (b l l) l)) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) l) (b (b (b l l) (b (b l l) (b l l))) (b l (b l
  l)))))))

theorem part115 : tree (primary 6) direction 34 (L (L (L (R (L (L (L (L start)))))))) = true := by
  apply tree_of_quick plan115
  decide +kernel

private def plan116 : Plan :=
  (b (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b
  l l) (b l l)) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b l l) l) (b l l)) (b (b l l) l)) (b (b l
  l) (b l l))) (b (b (b (b l l) l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b (b l l) l) (b l l))
  (b (b l l) l)) (b (b (b l l) l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l
  l)) (b (b (b l l) (b l l)) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))))))

theorem part116 : tree (primary 6) direction 33 (L (R (L (L (R (L (L (L (L start))))))))) = true := by
  apply tree_of_quick plan116
  decide +kernel

end D7
end Segments.Subdivision
