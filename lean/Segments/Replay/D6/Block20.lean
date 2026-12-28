-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D6

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan141 : Plan :=
  (b l (b (b (b (b (b l l) (b (b (b l l) (b (b l l) l)) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b
  (b (b l l) (b l l)) (b (b l (b l l)) (b l (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b l l)) (b (b (b
  (b l l) (b (b l l) l)) (b l (b l l))) l))) (b (b (b (b l l) (b (b l l) (b l l))) (b l (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l))))) (b (b (b l (b (b l l) (b l l))) (b l
  (b (b l l) (b l l)))) (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) l) (b (b (b l l) (b l l)) l))) (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)))))))

theorem part141 : tree (primary 5) direction 38 (R (L (L (L start)))) = true := by
  apply tree_of_quick plan141
  decide +kernel

private def plan142 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b (b (b (b l l) l) (b (b l (b l l)) (b l (b l l)))) (b (b l l) (b (b l (b
  l l)) (b l (b l l)))))) (b (b l l) (b (b (b l l) (b (b l l) (b l l))) (b l (b (b l l) l))))) (b (b (b
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) l) l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  l)))) (b (b (b (b (b l l) l) (b l l)) (b l l)) (b (b l l) l)))) (b (b (b (b (b l l) (b l l)) (b (b l l)
  l)) (b l l)) (b (b l l) l)))) (b (b (b l l) l) (b l l))) (b (b (b (b (b (b (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) l) l)) (b (b (b (b l l) l) (b (b l l) l)) l)) (b l l)) (b (b (b (b l l)
  l) l) l)) (b l l)) (b (b l l) l)) l)) l) l)

theorem part142 : tree (primary 5) direction 39 (R (L (L start))) = true := by
  apply tree_of_quick plan142
  decide +kernel

private def plan143 : Plan :=
  l

theorem part143 : tree (primary 5) direction 40 (R (L start)) = true := by
  apply tree_of_quick plan143
  decide +kernel

private def plan144 : Plan :=
  l

theorem part144 : tree (primary 5) direction 41 (R start) = true := by
  apply tree_of_quick plan144
  decide +kernel

end D6
end Segments.Subdivision
