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

private def plan63 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b
  l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l)))) (b (b (b (b (b (b l l) (b l l)) l) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l))
  l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l)))
  (b l (b (b l l) (b l l))))))))

theorem part63 : tree (primary 10) direction 22 (R (L (L (L (R (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan63
  decide +kernel

private def plan64 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) l)))) (b (b (b l l) l) (b (b
  l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part64 : tree (primary 10) direction 23 (R (L (L (R (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan64
  decide +kernel

private def plan65 : Plan :=
  (b (b (b (b (b l (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b (b (b l l) (b l
  l)) l) (b (b (b l l) (b l l)) l)) (b (b l l) (b l l)))) l)) l) (b (b (b (b (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b l l) (b l l))) (b (b (b l (b (b l l) l)) (b
  l l)) (b (b l l) (b (b l l) l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b l (b (b l (b l l)) l))))

theorem part65 : tree (primary 10) direction 24 (R (L (R (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan65
  decide +kernel

end D11
end Segments.Subdivision
