-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D16

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan7 : Plan :=
  (b l (b (b (b (b (b (b l (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b
  l l)) (b l (b l l)))) l)) l) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))) l) (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l
  l) (b l l)) l) (b (b (b l l) (b l l)) l)))) l)) l))

theorem part7 : tree (primary 15) direction 24 (R (R (R (R (L (R (L (R (L (L (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan7
  decide +kernel

private def plan8 : Plan :=
  l

theorem part8 : tree (primary 15) direction 28 (R (R (L (R (L (L (L (L (L (L (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan8
  decide +kernel

private def plan9 : Plan :=
  l

theorem part9 : tree (primary 15) direction 30 (R (R (L (L (L (L (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan9
  decide +kernel

private def plan10 : Plan :=
  l

theorem part10 : tree (primary 15) direction 32 (R (L (L (L (L (L (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan10
  decide +kernel

private def plan11 : Plan :=
  l

theorem part11 : tree (primary 15) direction 26 (L (L (L (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan11
  decide +kernel

private def plan12 : Plan :=
  (b (b l l) l)

theorem part12 : tree (primary 15) direction 24 (L (L (R (L (L (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan12
  decide +kernel

private def plan13 : Plan :=
  (b (b (b (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b l (b (b l l) (b l l)))))) (b l (b (b (b l l) (b (b (b l l) (b l l)) l)) l))) (b (b (b (b (b l l) l)
  (b (b l (b (b l l) (b l l))) (b l (b (b l l) l)))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b
  l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) l) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b l (b (b l (b l l)) l)))))) l)

theorem part13 : tree (primary 15) direction 23 (L (R (L (R (L (L (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan13
  decide +kernel

private def plan14 : Plan :=
  (b (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l (b (b l l) (b l l))) (b l (b
  (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l))) (b (b (b l l) (b l l)) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b l (b (b
  (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b (b (b l l) l) (b (b l
  (b (b l l) l)) (b l l)))))) (b l (b (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) l) (b (b (b
  (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) l)) l)))

theorem part14 : tree (primary 15) direction 23 (R (R (L (R (L (L (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan14
  decide +kernel

private def plan15 : Plan :=
  l

theorem part15 : tree (primary 15) direction 24 (L (R (R (L (L (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan15
  decide +kernel

end D16
end Segments.Subdivision
