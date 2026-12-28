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

private def plan66 : Plan :=
  (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l (b (b l l) (b l l))) (b l l)) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l)
  (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))))) (b (b (b l l) (b l l))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))))

theorem part66 : tree (primary 10) direction 24 (L (R (R (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan66
  decide +kernel

private def plan67 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) l) (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b l l)))) (b (b l l) (b (b l (b l l)) l)))))

theorem part67 : tree (primary 10) direction 23 (L (R (R (R (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan67
  decide +kernel

private def plan68 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l)
  l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))))) (b
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part68 : tree (primary 10) direction 23 (R (R (R (R (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan68
  decide +kernel

private def plan69 : Plan :=
  l

theorem part69 : tree (primary 10) direction 26 (L (R (R (L (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan69
  decide +kernel

end D11
end Segments.Subdivision
