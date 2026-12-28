-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D15

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan35 : Plan :=
  (b (b (b (b (b l (b (b l l) l)) l) (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l)
  l) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))))) (b l (b (b (b (b l l) l) (b (b l l) (b l l))) (b
  l (b (b l l) (b l l)))))) (b (b (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) l) (b (b (b (b
  (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) l)) l) (b (b (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l))
  l) (b (b (b l l) (b l l)) l))) (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) l)))

theorem part35 : tree (primary 14) direction 25 (L (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan35
  decide +kernel

private def plan36 : Plan :=
  (b (b (b l (b (b l (b (b l l) l)) l)) l) (b (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b
  l l))) (b l (b (b l l) l))))) (b (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)) l) (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b l (b (b l (b l
  l)) l))))) (b (b (b (b l l) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l))
  (b l (b l l))))) (b (b (b l (b (b l l) (b l l))) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))))

theorem part36 : tree (primary 14) direction 25 (R (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan36
  decide +kernel

private def plan37 : Plan :=
  (b l (b (b l (b (b l (b (b l (b (b (b l l) (b l l)) l)) l)) l)) l))

theorem part37 : tree (primary 14) direction 26 (R (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan37
  decide +kernel

private def plan38 : Plan :=
  (b (b l (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l))) (b
  l (b (b l l) (b l l))))) (b (b (b l l) l) (b (b l l) (b l l))))) (b l (b (b l (b (b l l) (b l l))) (b l
  (b l l)))))) (b l (b (b l (b (b l l) (b l l))) l)))

theorem part38 : tree (primary 14) direction 26 (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan38
  decide +kernel

end D15
end Segments.Subdivision
