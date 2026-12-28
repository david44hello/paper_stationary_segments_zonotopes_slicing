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

private def plan55 : Plan :=
  (b (b (b (b l (b l l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))))

theorem part55 : tree (primary 11) direction 22 (L (L (R (L (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan55
  decide +kernel

private def plan56 : Plan :=
  (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) l)) (b l l))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b
  (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l)))))

theorem part56 : tree (primary 11) direction 21 (L (R (L (R (L (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan56
  decide +kernel

private def plan57 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) l)))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b
  l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))))))

theorem part57 : tree (primary 11) direction 21 (R (R (L (R (L (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan57
  decide +kernel

private def plan58 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l (b (b l l) l)) (b
  l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b
  (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) l)))))) (b (b (b l (b (b l l) (b l
  l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))))))

theorem part58 : tree (primary 11) direction 23 (R (R (L (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan58
  decide +kernel

private def plan59 : Plan :=
  (b l (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l
  l))) (b l (b l l)))))) (b (b (b l l) l) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l
  l)))))))

theorem part59 : tree (primary 11) direction 25 (R (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan59
  decide +kernel

end D12
end Segments.Subdivision
