-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D14

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan45 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b (b
  (b l l) l) (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b l l)))) (b l (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))))))

theorem part45 : tree (primary 13) direction 23 (R (R (R (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan45
  decide +kernel

private def plan46 : Plan :=
  (b l (b l l))

theorem part46 : tree (primary 13) direction 26 (R (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan46
  decide +kernel

private def plan47 : Plan :=
  (b (b l (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l (b (b l l) (b l l))) (b l
  (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l
  l) (b l l))))))) (b (b (b l l) l) (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l l))) (b l
  (b (b l l) (b l l))))))) (b l (b (b l (b (b l (b (b l l) (b l l))) (b l l))) (b l (b (b l l) (b l
  l))))))

theorem part47 : tree (primary 13) direction 26 (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan47
  decide +kernel

private def plan48 : Plan :=
  (b (b (b (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) l)) l) (b (b (b (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b
  l l) (b l l)) (b l (b l l))))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b l (b
  (b l (b (b l (b l l)) l)) l)))) l)

theorem part48 : tree (primary 13) direction 25 (L (R (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan48
  decide +kernel

end D14
end Segments.Subdivision
