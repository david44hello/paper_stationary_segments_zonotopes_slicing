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

private def plan52 : Plan :=
  (b (b (b (b l (b (b l (b (b l (b l l)) l)) l)) l) (b (b (b (b (b (b (b l l) (b (b (b l l) (b l l)) l))
  l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l))))
  l) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b l l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))))) (b l (b (b (b l l) (b l l)) l)))) l)) l)

theorem part52 : tree (primary 10) direction 25 (L (R (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan52
  decide +kernel

private def plan53 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b
  l l)) l)) (b l (b l l))) (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b l l) (b l l)))))

theorem part53 : tree (primary 10) direction 21 (L (L (L (L (R (R (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan53
  decide +kernel

private def plan54 : Plan :=
  (b (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l)
  l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part54 : tree (primary 10) direction 21 (R (L (L (L (R (R (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan54
  decide +kernel

private def plan55 : Plan :=
  (b l (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) l))

theorem part55 : tree (primary 10) direction 22 (R (L (L (R (R (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan55
  decide +kernel

end D11
end Segments.Subdivision
