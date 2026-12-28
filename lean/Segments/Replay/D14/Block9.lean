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

private def plan49 : Plan :=
  (b (b (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l)
  l))))) (b (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) l) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b (b
  l l) (b l l)) l))))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))))))

theorem part49 : tree (primary 13) direction 24 (L (R (R (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan49
  decide +kernel

private def plan50 : Plan :=
  (b l (b (b (b (b l (b l l)) l) (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) l)) l))

theorem part50 : tree (primary 13) direction 24 (R (R (R (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan50
  decide +kernel

private def plan51 : Plan :=
  l

theorem part51 : tree (primary 13) direction 30 (R (L (L (R (L (L (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan51
  decide +kernel

private def plan52 : Plan :=
  l

theorem part52 : tree (primary 13) direction 28 (L (L (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan52
  decide +kernel

private def plan53 : Plan :=
  (b l l)

theorem part53 : tree (primary 13) direction 26 (L (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan53
  decide +kernel

private def plan54 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l l))) (b (b (b
  l l) l) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l l)))) (b (b (b
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b l (b
  l l))) (b (b (b l (b (b l l) (b l l))) (b l (b l l))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l
  l)) l)))) l) (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) l) l) (b l l))) (b (b (b l l) (b l l)) (b (b
  l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))))))

theorem part54 : tree (primary 13) direction 25 (L (R (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan54
  decide +kernel

private def plan55 : Plan :=
  (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b
  l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l)
  (b (b l l) (b l l)))))))

theorem part55 : tree (primary 13) direction 25 (R (R (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan55
  decide +kernel

private def plan56 : Plan :=
  (b l (b (b l (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l l))) (b l (b (b l l) (b l
  l))))) (b l (b (b l (b (b l l) l)) (b l l)))))

theorem part56 : tree (primary 13) direction 27 (R (R (L (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan56
  decide +kernel

private def plan57 : Plan :=
  (b l (b (b l l) l))

theorem part57 : tree (primary 13) direction 29 (R (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan57
  decide +kernel

end D14
end Segments.Subdivision
