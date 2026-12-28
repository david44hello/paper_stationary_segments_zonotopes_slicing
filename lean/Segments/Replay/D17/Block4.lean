-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D17

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan25 : Plan :=
  (b l (b (b (b (b l (b (b l l) (b l l))) (b l l)) (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l)
  l))) (b (b l l) (b (b (b l l) (b l l)) l))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) l) (b l
  l))))) (b (b (b l l) l) (b (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l))) (b l (b (b l l) (b l
  l)))))))

theorem part25 : tree (primary 16) direction 25 (R (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan25
  decide +kernel

private def plan26 : Plan :=
  (b l (b (b (b l l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) l)) l))

theorem part26 : tree (primary 16) direction 26 (R (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan26
  decide +kernel

private def plan27 : Plan :=
  (b (b (b l (b (b l (b (b l (b (b l l) l)) (b l l))) (b l (b (b l l) l)))) l) (b (b (b (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b l (b (b (b l l) (b l
  l)) l))) (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) l) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))))) l) (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b l (b (b l l) (b l l))))) (b (b (b l l) l) (b (b l (b (b l l) l)) (b l l)))) (b (b (b (b
  (b l (b l l)) l) (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) l) (b (b l l) (b l l)))) (b l (b (b l (b l l)) l)))))))

theorem part27 : tree (primary 16) direction 27 (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan27
  decide +kernel

private def plan28 : Plan :=
  (b l (b l l))

theorem part28 : tree (primary 16) direction 30 (R (L (L (R (L (L (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan28
  decide +kernel

private def plan29 : Plan :=
  (b (b l (b (b l (b (b (b (b l (b (b l l) (b l l))) l) (b (b (b (b l (b (b l l) (b l l))) (b l l)) (b (b
  (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b
  l l) l) (b (b l l) (b l l))) (b l (b (b l l) l)))))) (b l (b (b (b (b l l) l) (b (b l l) (b l l))) (b l
  (b (b l l) l)))))) (b l (b (b l (b (b l l) l)) l)))) l)

theorem part29 : tree (primary 16) direction 30 (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan29
  decide +kernel

end D17
end Segments.Subdivision
