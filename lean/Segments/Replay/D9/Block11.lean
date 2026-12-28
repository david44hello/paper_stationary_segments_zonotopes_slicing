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

private def plan84 : Plan :=
  (b (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b l l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))))) (b (b (b l (b l l)) l) (b (b (b l l) (b (b (b l l) (b l l)) l)) (b l (b l
  l))))) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b (b l l) (b l l))
  l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))) (b l (b (b
  (b (b l (b l l)) l) (b (b (b l l) (b (b l (b l l)) l)) (b l (b l l)))) (b l (b l l)))))

theorem part84 : tree (primary 8) direction 29 (R (L (L (R (L (L (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan84
  decide +kernel

private def plan85 : Plan :=
  l

theorem part85 : tree (primary 8) direction 30 (R (L (R (L (L (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan85
  decide +kernel

private def plan86 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b (b (b l l) l) (b (b l l) l)) (b l l)) (b (b (b (b l l) l) (b (b l l) l)) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))))) (b (b (b (b (b (b (b (b l l) l) l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part86 : tree (primary 8) direction 29 (L (L (R (R (L (L (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan86
  decide +kernel

private def plan87 : Plan :=
  (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b l l) (b (b
  l l) (b l l))) (b l (b l l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b l l))))))

theorem part87 : tree (primary 8) direction 29 (R (L (R (R (L (L (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan87
  decide +kernel

private def plan88 : Plan :=
  (b (b (b (b (b l (b l l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b l l) (b (b l (b l l)) l)))) (b l (b l l))) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l))
  (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) l)) (b (b l l) l)) (b (b (b l l) (b l l)) (b l l))))
  (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part88 : tree (primary 8) direction 30 (R (R (R (L (L (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan88
  decide +kernel

private def plan89 : Plan :=
  (b (b (b l (b (b l (b (b l (b (b l l) l)) l)) l)) l) (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l))))) (b (b (b l (b l l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b l (b (b l l) l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b
  (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l) l) (b (b l
  l) (b l l))) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) l)) (b (b l l) l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))))))

theorem part89 : tree (primary 8) direction 33 (R (L (R (L (L (L (L (L (L start))))))))) = true := by
  apply tree_of_quick plan89
  decide +kernel

private def plan90 : Plan :=
  (b (b (b l (b (b l (b (b (b l l) (b (b l (b l l)) l)) (b l (b l l)))) l)) l) (b (b (b (b (b (b (b (b (b
  l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b l (b l
  l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b l l))) (b (b (b l
  l) l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b (b
  l l) l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) (b
  l (b l l))) (b (b (b (b (b l l) l) l) (b (b l l) l)) (b (b l l) (b l l))))))

theorem part90 : tree (primary 8) direction 34 (R (R (L (L (L (L (L (L start)))))))) = true := by
  apply tree_of_quick plan90
  decide +kernel

private def plan91 : Plan :=
  (b l (b (b l (b (b (b l l) (b l l)) l)) l))

theorem part91 : tree (primary 8) direction 36 (R (L (L (L (L (L start)))))) = true := by
  apply tree_of_quick plan91
  decide +kernel

end D9
end Segments.Subdivision
