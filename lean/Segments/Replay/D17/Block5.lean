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

private def plan30 : Plan :=
  (b (b (b (b (b (b l (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) l)) l) (b (b (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b l (b (b (b l l) (b l l)) l))) (b (b (b l
  (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) l) (b (b l l) (b l
  l)))))) (b l (b l l)))) l) (b (b (b (b (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l))) (b l (b
  (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b
  l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))))) (b l (b (b (b
  (b l (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) l)))) l)

theorem part30 : tree (primary 16) direction 29 (L (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan30
  decide +kernel

private def plan31 : Plan :=
  (b (b (b (b (b l (b (b l (b (b l l) l)) (b l l))) (b l (b (b l l) l))) (b (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l
  l)) l))) (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) l) (b (b l l) (b l l))))))) (b l (b (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l))) (b l (b
  (b l l) l))))) (b (b (b l (b (b l (b (b (b l l) (b l l)) l)) l)) l) (b (b (b (b (b (b (b l l) (b l l))
  l) (b (b l l) l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b l (b (b l (b l l))
  l)))))

theorem part31 : tree (primary 16) direction 29 (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan31
  decide +kernel

private def plan32 : Plan :=
  l

theorem part32 : tree (primary 16) direction 32 (R (R (L (L (L (L (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan32
  decide +kernel

private def plan33 : Plan :=
  l

theorem part33 : tree (primary 16) direction 34 (R (L (L (L (L (L (L (L start)))))))) = true := by
  apply tree_of_quick plan33
  decide +kernel

end D17
end Segments.Subdivision
