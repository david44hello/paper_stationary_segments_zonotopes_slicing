-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D5

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan243 : Plan :=
  (b (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) l)))) (b (b (b (b l l)
  (b l l)) l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) l) (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) l)) (b (b l l) (b l l)))) (b (b (b l l) l) l))) (b
  l l)) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b l l))) l) (b (b
  (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)) l)) l))

theorem part243 : tree (primary 4) direction 33 (R (R (R (R (R (L (L (L (L start))))))))) = true := by
  apply tree_of_quick plan243
  decide +kernel

private def plan244 : Plan :=
  l

theorem part244 : tree (primary 4) direction 37 (L (R (L (L (L start))))) = true := by
  apply tree_of_quick plan244
  decide +kernel

private def plan245 : Plan :=
  (b (b (b (b (b l (b (b l l) l)) l) (b (b (b (b l (b l l)) (b l l)) (b (b (b l l) (b (b l l) l)) (b l (b
  l l)))) (b (b (b l l) l) (b (b l (b l l)) (b l l))))) (b l (b (b (b l l) (b (b l l) (b l l))) (b l (b
  (b l l) (b l l)))))) (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l (b l l)) (b l (b l l)))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b l l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b l l) (b l
  l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l l) l) (b (b l l) (b
  l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b (b l l) l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b (b l l) l) (b (b l l) l)) l) (b (b l l) l)) l) (b
  (b l l) l))) (b (b (b (b (b l (b (b l l) l)) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) l))))) l)))

theorem part245 : tree (primary 4) direction 36 (L (R (R (L (L (L start)))))) = true := by
  apply tree_of_quick plan245
  decide +kernel

private def plan246 : Plan :=
  (b (b (b l (b (b l (b l l)) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b
  (b l l) l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) l) (b (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) l)))

theorem part246 : tree (primary 4) direction 36 (R (R (R (L (L (L start)))))) = true := by
  apply tree_of_quick plan246
  decide +kernel

private def plan247 : Plan :=
  (b (b (b (b (b (b (b (b (b l (b (b l l) l)) (b l (b l l))) (b (b (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l (b l l)) (b l l)) (b (b (b l l) (b
  (b l l) (b l l))) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b l l)
  (b (b l l) (b l l))) (b (b l l) (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) l)) (b l l))))) (b
  (b (b l l) l) (b (b l (b (b l l) l)) l))) (b (b (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l)
  (b l l)))) (b (b (b l l) (b l l)) (b (b l l) l))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) l)) (b l
  l)) (b (b (b (b l l) l) (b l l)) (b l l))) (b (b (b l l) l) l))) (b (b (b l l) (b l l)) (b (b l l) l)))
  (b (b (b (b (b (b l l) l) (b (b l l) l)) (b l l)) (b (b l l) l)) (b l l))) (b (b (b l l) l) l))) (b l
  l)) (b (b (b (b (b (b (b l l) l) l) l) l) l) l)) l) l)

theorem part247 : tree (primary 4) direction 39 (R (L (L start))) = true := by
  apply tree_of_quick plan247
  decide +kernel

private def plan248 : Plan :=
  l

theorem part248 : tree (primary 4) direction 40 (R (L start)) = true := by
  apply tree_of_quick plan248
  decide +kernel

private def plan249 : Plan :=
  l

theorem part249 : tree (primary 4) direction 41 (R start) = true := by
  apply tree_of_quick plan249
  decide +kernel

end D5
end Segments.Subdivision
