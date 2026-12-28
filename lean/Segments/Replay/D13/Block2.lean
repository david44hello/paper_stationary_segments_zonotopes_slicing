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

private def plan9 : Plan :=
  (b l (b (b (b (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b l (b (b l (b (b l l) (b
  l l))) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))) (b (b l l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l
  (b l l))))))) (b l (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b
  l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b
  (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))))

theorem part9 : tree (primary 12) direction 21 (L (L (L (R (R (R (L (L (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan9
  decide +kernel

private def plan10 : Plan :=
  (b l (b (b l (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b l l))))) (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))))) (b l (b (b
  l (b (b l (b (b l l) l)) (b l l))) (b l (b (b l l) (b l l)))))))

theorem part10 : tree (primary 12) direction 21 (R (L (L (R (R (R (L (L (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan10
  decide +kernel

private def plan11 : Plan :=
  (b (b (b l (b (b (b (b l (b l l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)) l)) l))
  l) (b (b (b (b (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  l) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  l l) (b (b (b l l) (b l l)) l)))) l) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b l (b (b (b l l) (b (b l (b
  l l)) l)) l)))) l))

theorem part11 : tree (primary 12) direction 22 (R (L (R (R (R (L (L (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan11
  decide +kernel

private def plan12 : Plan :=
  (b (b l (b (b l (b (b l (b (b l l) l)) l)) l)) l)

theorem part12 : tree (primary 12) direction 22 (L (R (R (R (R (L (L (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan12
  decide +kernel

end D13
end Segments.Subdivision
