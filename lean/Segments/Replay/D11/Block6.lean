-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D11

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan28 : Plan :=
  (b (b (b l (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b l (b (b l (b (b l l)
  (b l l))) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b
  l l) (b l l)))) (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l)
  l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))))))

theorem part28 : tree (primary 10) direction 21 (R (R (R (L (L (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan28
  decide +kernel

private def plan29 : Plan :=
  l

theorem part29 : tree (primary 10) direction 23 (L (R (L (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan29
  decide +kernel

private def plan30 : Plan :=
  (b (b (b (b (b l (b (b l (b l l)) l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b (b l (b l l))
  l)) (b l (b l l)))) l)) l) (b (b (b (b (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l
  l)))) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b l l) (b (b l (b l l)) l)))) (b l (b (b l (b l l)) l))) (b (b (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  l) (b (b (b l l) (b l l)) (b l (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b (b l (b l l)) l)) (b l (b l
  l)))))) l))

theorem part30 : tree (primary 10) direction 22 (L (R (R (L (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan30
  decide +kernel

private def plan31 : Plan :=
  l

theorem part31 : tree (primary 10) direction 22 (R (R (R (L (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan31
  decide +kernel

end D11
end Segments.Subdivision
