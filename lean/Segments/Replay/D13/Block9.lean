-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D13

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan48 : Plan :=
  (b (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l (b (b l l)
  (b l l))) (b l (b (b l l) l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))))) (b (b (b (b (b (b (b (b l l)
  (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b l (b l l))) (b (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)))) l) (b
  (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))))) (b (b
  (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)))))

theorem part48 : tree (primary 12) direction 23 (R (R (R (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan48
  decide +kernel

private def plan49 : Plan :=
  l

theorem part49 : tree (primary 12) direction 26 (R (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan49
  decide +kernel

private def plan50 : Plan :=
  (b (b (b l (b (b l l) l)) l) (b (b (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l l))) (b
  l (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b (b (b l (b (b l l) (b
  l l))) (b l l)) (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l l) (b l
  l))) (b l (b (b l l) (b l l)))))))))

theorem part50 : tree (primary 12) direction 25 (L (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan50
  decide +kernel

private def plan51 : Plan :=
  (b l (b (b (b (b l l) l) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b l (b
  (b l (b (b l l) l)) (b l l)))))

theorem part51 : tree (primary 12) direction 25 (R (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan51
  decide +kernel

end D13
end Segments.Subdivision
