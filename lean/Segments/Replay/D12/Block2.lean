-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D12

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan12 : Plan :=
  (b (b l (b (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) l)))) (b l (b (b l l) (b l l))))) (b l (b
  (b l (b (b l l) l)) l)))

theorem part12 : tree (primary 11) direction 20 (L (L (R (L (R (L (R (R (L (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))))) = true := by
  apply tree_of_quick plan12
  decide +kernel

private def plan13 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b l l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))))) l)
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) (b l
  l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l
  l)) l)) l))))

theorem part13 : tree (primary 11) direction 20 (R (L (R (L (R (L (R (R (L (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))))) = true := by
  apply tree_of_quick plan13
  decide +kernel

private def plan14 : Plan :=
  l

theorem part14 : tree (primary 11) direction 20 (L (R (R (L (R (L (R (R (L (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))))) = true := by
  apply tree_of_quick plan14
  decide +kernel

private def plan15 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l
  l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)))))

theorem part15 : tree (primary 11) direction 19 (L (R (R (R (L (R (L (R (R (L (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))))) = true := by
  apply tree_of_quick plan15
  decide +kernel

private def plan16 : Plan :=
  (b (b (b l (b (b l (b (b l l) (b l l))) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b
  (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b
  l l) (b l l)))))))

theorem part16 : tree (primary 11) direction 19 (R (R (R (R (L (R (L (R (R (L (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))))) = true := by
  apply tree_of_quick plan16
  decide +kernel

end D12
end Segments.Subdivision
