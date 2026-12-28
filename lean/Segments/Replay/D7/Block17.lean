-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D7

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan117 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l
  l)) (b (b l l) (b l l)))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part117 : tree (primary 6) direction 33 (R (R (L (L (R (L (L (L (L start))))))))) = true := by
  apply tree_of_quick plan117
  decide +kernel

private def plan118 : Plan :=
  (b (b (b l (b (b (b l l) (b (b l (b l l)) (b l l))) (b l (b (b l l) (b l l))))) (b l (b (b l (b (b l l)
  (b l l))) (b l (b (b l l) (b l l)))))) (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  l l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b
  l l) (b l l))))) (b (b (b (b l l) (b (b l l) l)) (b l (b l l))) (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) l))))) (b (b (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l)
  (b l l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l (b l l)) (b l (b l l))) (b (b (b
  (b l l) l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) (b l l)) (b (b (b l l) (b l l)) (b (b l
  l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))))

theorem part118 : tree (primary 6) direction 35 (R (L (R (L (L (L (L start))))))) = true := by
  apply tree_of_quick plan118
  decide +kernel

private def plan119 : Plan :=
  (b (b (b (b (b (b (b (b (b l l) l) (b (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b l l)) (b
  (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) (b l l)))) (b (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l
  l)) (b (b (b l l) (b l l)) (b l l))))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b (b l l) l)) (b l
  (b l l))))) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) (b l l)) (b (b (b l l) (b l l)) (b l l)))) (b (b (b (b (b l l) (b
  (b l l) l)) (b (b l l) (b l l))) (b (b (b (b l l) l) (b (b l l) (b l l))) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b
  l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b l (b l l)) (b l l)) (b
  (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l)))))))

theorem part119 : tree (primary 6) direction 36 (R (R (L (L (L (L start)))))) = true := by
  apply tree_of_quick plan119
  decide +kernel

private def plan120 : Plan :=
  (b l (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l (b l l)) (b l l)) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l
  l)) (b (b (b l l) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))))) (b (b (b l l) (b l l)) (b (b (b (b
  l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l
  (b (b l l) (b l l))) (b l (b (b l l) (b l l)))))))))

theorem part120 : tree (primary 6) direction 38 (R (L (L (L start)))) = true := by
  apply tree_of_quick plan120
  decide +kernel

private def plan121 : Plan :=
  (b (b (b (b (b (b (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b l (b (b l (b (b l l)
  (b l l))) (b l (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))) (b (b (b l l) (b l l)) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) l))))) (b (b (b (b (b l l) (b l l)) (b (b l (b l
  l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) l))) (b (b (b (b l l) l) l) (b l l))))) (b (b (b l (b
  (b l (b (b l l) l)) l)) l) (b (b (b (b l l) l) l) l))) (b (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) l) (b (b l l) l))) (b (b (b (b l l) (b l l)) (b l l)) (b (b l l) l))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b l l))) (b (b l l) l)) (b (b (b (b (b (b l l) l) (b (b l l)
  l)) l) (b (b l l) l)) l)) l)) l) (b (b (b (b l l) l) l) l))

theorem part121 : tree (primary 6) direction 39 (R (L (L start))) = true := by
  apply tree_of_quick plan121
  decide +kernel

private def plan122 : Plan :=
  l

theorem part122 : tree (primary 6) direction 40 (R (L start)) = true := by
  apply tree_of_quick plan122
  decide +kernel

private def plan123 : Plan :=
  l

theorem part123 : tree (primary 6) direction 41 (R start) = true := by
  apply tree_of_quick plan123
  decide +kernel

end D7
end Segments.Subdivision
