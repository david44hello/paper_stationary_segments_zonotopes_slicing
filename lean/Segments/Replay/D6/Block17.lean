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

private def plan120 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b (b (b
  l l) (b l l)) (b l (b l l)))) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b l l)))))) (b
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b
  (b l l) l) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))) (b (b (b l l) (b l l)) (b (b l l) l))))))

theorem part120 : tree (primary 5) direction 30 (L (L (L (R (R (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan120
  decide +kernel

private def plan121 : Plan :=
  (b (b (b (b l l) (b (b (b l l) (b l l)) (b l (b l l)))) (b l (b l l))) (b (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part121 : tree (primary 5) direction 30 (R (L (L (R (R (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan121
  decide +kernel

private def plan122 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b
  l l)) (b (b l l) l)) (b (b (b l l) (b l l)) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b (b l
  l) (b l l)) (b l l)) (b (b l l) (b l l))) (b (b l l) (b l l))))) (b (b (b (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) l))
  (b (b (b l l) (b l l)) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) l)))) (b (b (b (b (b l l) l) (b (b l l) l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part122 : tree (primary 5) direction 30 (L (R (L (R (R (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan122
  decide +kernel

private def plan123 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part123 : tree (primary 5) direction 30 (R (R (L (R (R (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan123
  decide +kernel

private def plan124 : Plan :=
  (b (b (b (b l l) (b (b (b l l) (b (b (b l l) (b l l)) l)) (b l (b l l)))) (b l (b l l))) (b (b (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b
  l l) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l))))))

theorem part124 : tree (primary 5) direction 32 (R (R (R (R (L (L (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan124
  decide +kernel

private def plan125 : Plan :=
  (b l (b (b l (b (b (b l l) (b (b (b l l) (b (b (b l l) (b l l)) (b l (b l l)))) (b (b l l) (b l l))))
  (b l (b (b l (b l l)) l)))) (b l (b l l))))

theorem part125 : tree (primary 5) direction 36 (R (L (L (L (L (L start)))))) = true := by
  apply tree_of_quick plan125
  decide +kernel

private def plan126 : Plan :=
  (b (b l (b (b l (b (b l (b l l)) (b l l))) (b l (b (b l l) (b l l))))) (b l (b (b l (b l l)) (b l l))))

theorem part126 : tree (primary 5) direction 32 (L (L (L (L (L (R (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan126
  decide +kernel

private def plan127 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b (b l l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l
  l) l)) (b (b l l) (b l l)))))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b l l)) (b (b l l) (b l l))))) (b
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) l))) (b (b (b (b l
  l) (b l l)) (b (b l l) l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) l) (b
  l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part127 : tree (primary 5) direction 31 (L (R (L (L (L (L (R (L (L (L (L start))))))))))) = true := by
  apply tree_of_quick plan127
  decide +kernel

end D6
end Segments.Subdivision
