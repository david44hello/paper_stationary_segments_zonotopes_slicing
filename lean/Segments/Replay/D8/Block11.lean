-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D8

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan84 : Plan :=
  (b (b (b (b l l) (b (b (b l l) (b l l)) l)) (b l (b l l))) (b (b (b (b (b (b l (b l l)) l) (b (b (b l
  l) (b l l)) l)) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b l l)))) (b (b l l) (b (b (b l l) (b l l)) l)))) (b (b l l) (b (b l (b l l)) l))))

theorem part84 : tree (primary 7) direction 24 (R (L (L (L (R (L (R (L (L (L (L (R (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan84
  decide +kernel

private def plan85 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b (b l l) (b (b l l) (b l l))) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b l l))
  (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b l l))))) (b (b (b (b l l) (b (b l (b l l))
  l)) (b l (b l l))) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l l))) (b (b l l) (b l
  l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l (b (b l l) l)) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))))))

theorem part85 : tree (primary 7) direction 25 (R (L (L (R (L (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan85
  decide +kernel

private def plan86 : Plan :=
  (b (b (b l (b (b l (b l l)) l)) l) (b (b (b (b (b l l) (b (b l (b l l)) l)) l) (b (b (b (b (b l l) (b l
  l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l)))) (b l (b l l))))

theorem part86 : tree (primary 7) direction 26 (R (L (R (L (R (L (L (L (L (R (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan86
  decide +kernel

private def plan87 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l l))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b l l) (b
  l l)) (b (b l (b l l)) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b
  l l) (b l l))))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))))

theorem part87 : tree (primary 7) direction 26 (L (R (R (L (R (L (L (L (L (R (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan87
  decide +kernel

private def plan88 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) l) (b (b (b (b l (b
  l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) (b (b l l) (b l l))))) (b (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l))))) (b
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b
  l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))))

theorem part88 : tree (primary 7) direction 26 (R (R (R (L (R (L (L (L (L (R (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan88
  decide +kernel

private def plan89 : Plan :=
  (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l)
  (b l l))) (b l (b l l)))))) (b l (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l)
  (b l l))))))

theorem part89 : tree (primary 7) direction 28 (L (R (R (L (L (L (L (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan89
  decide +kernel

end D8
end Segments.Subdivision
