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

private def plan54 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b (b l (b l l)) l))
  (b l (b l l)))) (b (b l l) (b l l)))) (b (b l l) (b l l))) (b (b (b (b (b (b (b (b (b l l) (b l l)) l)
  (b (b (b l l) (b l l)) (b l l))) (b (b l l) (b l l))) (b (b (b (b l l) (b (b l l) (b l l))) (b l (b l
  l))) (b (b l l) (b l l)))) (b (b l l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l))))

theorem part54 : tree (primary 7) direction 22 (R (L (R (L (L (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan54
  decide +kernel

private def plan55 : Plan :=
  (b (b (b (b (b (b l (b (b l l) (b l l))) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b l l) (b (b l l) (b l l)))
  (b l (b l l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) l)
  (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b
  (b l l) l)))))))

theorem part55 : tree (primary 7) direction 22 (L (R (R (L (L (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan55
  decide +kernel

private def plan56 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l))
  l)))))

theorem part56 : tree (primary 7) direction 21 (L (R (R (R (L (L (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan56
  decide +kernel

private def plan57 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part57 : tree (primary 7) direction 21 (R (R (R (R (L (L (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan57
  decide +kernel

private def plan58 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) (b l l)))
  (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l))))))) (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l
  (b (b l l) l)) (b l l))))))

theorem part58 : tree (primary 7) direction 24 (L (R (L (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan58
  decide +kernel

private def plan59 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part59 : tree (primary 7) direction 22 (L (L (R (R (L (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan59
  decide +kernel

private def plan60 : Plan :=
  (b (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l)
  l) (b (b l l) (b l l))) (b l (b (b l l) l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l))))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))) (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l
  l) l) (b (b l l) (b l l))) (b l (b (b l l) l)))))))

theorem part60 : tree (primary 7) direction 22 (R (L (R (R (L (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan60
  decide +kernel

end D8
end Segments.Subdivision
