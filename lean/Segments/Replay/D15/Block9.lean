-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D15

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan50 : Plan :=
  (b (b l (b (b (b (b l (b (b l (b (b l l) (b l l))) (b l l))) (b l (b l l))) (b (b (b (b (b (b l (b (b l
  l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b l l)) (b l (b (b l l) l)))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b
  (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l
  l))))))) (b l (b (b (b (b l l) l) (b (b l (b (b l l) l)) (b l l))) (b l (b (b l l) l)))))) (b l (b (b l
  (b (b l l) l)) l)))

theorem part50 : tree (primary 14) direction 32 (L (L (L (R (L (L (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan50
  decide +kernel

private def plan51 : Plan :=
  (b (b (b (b (b (b (b l (b l l)) l) (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))) (b l (b (b l (b l l)) l)))) l) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) l) l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b l (b (b l
  (b l l)) l))) (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l l)) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l)))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b
  (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l))))))

theorem part51 : tree (primary 14) direction 32 (R (L (L (R (L (L (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan51
  decide +kernel

private def plan52 : Plan :=
  (b l (b (b (b (b l (b l l)) l) (b (b (b (b l l) l) (b (b l l) l)) (b l l))) (b l (b (b l l) l))))

theorem part52 : tree (primary 14) direction 33 (R (L (R (L (L (L (L (L (L start))))))))) = true := by
  apply tree_of_quick plan52
  decide +kernel

private def plan53 : Plan :=
  (b (b (b l (b (b (b l l) (b (b (b l l) (b l l)) l)) (b l (b l l)))) l) (b (b (b (b (b (b (b l l) l) l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b l l))) (b (b l l) (b l l))))

theorem part53 : tree (primary 14) direction 34 (R (R (L (L (L (L (L (L start)))))))) = true := by
  apply tree_of_quick plan53
  decide +kernel

private def plan54 : Plan :=
  l

theorem part54 : tree (primary 14) direction 36 (R (L (L (L (L (L start)))))) = true := by
  apply tree_of_quick plan54
  decide +kernel

private def plan55 : Plan :=
  (b (b (b (b (b l (b l l)) l) (b (b (b (b l l) l) (b l l)) (b l l))) (b l (b (b l l) l))) (b (b (b l l)
  l) l))

theorem part55 : tree (primary 14) direction 37 (R (L (L (L (L start))))) = true := by
  apply tree_of_quick plan55
  decide +kernel

private def plan56 : Plan :=
  (b l (b (b l l) (b l l)))

theorem part56 : tree (primary 14) direction 38 (R (L (L (L start)))) = true := by
  apply tree_of_quick plan56
  decide +kernel

private def plan57 : Plan :=
  (b (b (b (b (b l (b l l)) (b l (b (b l l) (b l l)))) (b l (b (b l l) l))) (b (b (b (b l l) (b (b l l)
  (b (b l l) l))) (b (b l l) l)) l)) (b (b (b l l) (b l l)) l))

theorem part57 : tree (primary 14) direction 39 (R (L (L start))) = true := by
  apply tree_of_quick plan57
  decide +kernel

private def plan58 : Plan :=
  l

theorem part58 : tree (primary 14) direction 40 (R (L start)) = true := by
  apply tree_of_quick plan58
  decide +kernel

private def plan59 : Plan :=
  l

theorem part59 : tree (primary 14) direction 41 (R start) = true := by
  apply tree_of_quick plan59
  decide +kernel

end D15
end Segments.Subdivision
