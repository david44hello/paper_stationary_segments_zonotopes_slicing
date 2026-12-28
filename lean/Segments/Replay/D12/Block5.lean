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

private def plan30 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b
  (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) l) (b (b (b (b l (b l l)) l) (b (b (b l
  l) (b l l)) l)) (b l (b l l)))))

theorem part30 : tree (primary 11) direction 19 (L (R (R (L (L (L (R (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))))) = true := by
  apply tree_of_quick plan30
  decide +kernel

private def plan31 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))))) (b
  (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b
  l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b l l) (b (b (b l l) (b l l)) l)))))

theorem part31 : tree (primary 11) direction 19 (R (R (R (L (L (L (R (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))))) = true := by
  apply tree_of_quick plan31
  decide +kernel

private def plan32 : Plan :=
  (b l (b (b l (b (b l (b (b l (b l l)) l)) l)) l))

theorem part32 : tree (primary 11) direction 22 (R (L (L (R (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan32
  decide +kernel

private def plan33 : Plan :=
  (b (b (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b l (b (b l l) (b l l)))) (b (b (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l)))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l)
  (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b
  (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l l)))))))

theorem part33 : tree (primary 11) direction 21 (L (L (R (L (R (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan33
  decide +kernel

private def plan34 : Plan :=
  (b (b (b l (b (b l l) (b l l))) l) (b (b (b (b (b l l) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l
  (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))))))

theorem part34 : tree (primary 11) direction 21 (R (L (R (L (R (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan34
  decide +kernel

end D12
end Segments.Subdivision
