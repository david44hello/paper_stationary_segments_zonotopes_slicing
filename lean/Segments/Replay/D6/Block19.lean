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

private def plan135 : Plan :=
  (b (b (b (b l l) (b l l)) (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l
  l) (b l l)) (b (b l (b l l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l
  l) l)) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l))))))) (b (b l l) (b (b (b (b l (b l l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b l l) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b l l) (b (b l l) (b l l))) (b (b l l)
  (b (b l l) (b l l))))))))

theorem part135 : tree (primary 5) direction 34 (L (R (L (R (L (L (L (L start)))))))) = true := by
  apply tree_of_quick plan135
  decide +kernel

private def plan136 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) l)) (b (b (b l l)
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))))))

theorem part136 : tree (primary 5) direction 33 (L (R (R (L (R (L (L (L (L start))))))))) = true := by
  apply tree_of_quick plan136
  decide +kernel

private def plan137 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part137 : tree (primary 5) direction 33 (R (R (R (L (R (L (L (L (L start))))))))) = true := by
  apply tree_of_quick plan137
  decide +kernel

private def plan138 : Plan :=
  (b (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b (b l l) (b l l)) (b l l))))) (b (b (b
  (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b
  l l)) (b (b (b l l) (b l l)) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l))))) (b
  (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b l l) (b l l)))))) (b (b (b (b l l) (b (b l (b l l)) (b l l))) (b l (b l l))) (b (b (b (b (b l l)
  (b l l)) (b l l)) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l l) l) (b (b l l) (b l l))))))

theorem part138 : tree (primary 5) direction 35 (L (R (R (L (L (L (L start))))))) = true := by
  apply tree_of_quick plan138
  decide +kernel

private def plan139 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b l (b l l)) (b l l)) (b (b
  (b l l) (b l l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b (b l l) (b l l)) (b l (b l l))))) (b (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) l))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b l l) (b l l)))))))

theorem part139 : tree (primary 5) direction 34 (L (R (R (R (L (L (L (L start)))))))) = true := by
  apply tree_of_quick plan139
  decide +kernel

private def plan140 : Plan :=
  (b (b (b (b (b (b l l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b (b l
  l) (b l l))) (b (b l l) (b (b l l) l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b l l) l) (b l l)) (b (b l l) l)) (b (b (b l l)
  (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) l) l)))))

theorem part140 : tree (primary 5) direction 34 (R (R (R (R (L (L (L (L start)))))))) = true := by
  apply tree_of_quick plan140
  decide +kernel

end D6
end Segments.Subdivision
