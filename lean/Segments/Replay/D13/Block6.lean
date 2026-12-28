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

private def plan33 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) l)))) (b (b l l) (b (b l l)
  (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b
  l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part33 : tree (primary 12) direction 21 (R (L (L (L (R (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan33
  decide +kernel

private def plan34 : Plan :=
  (b l (b (b (b l l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)) l)) l))

theorem part34 : tree (primary 12) direction 22 (R (L (L (R (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan34
  decide +kernel

private def plan35 : Plan :=
  (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l
  l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l))))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b
  l (b (b l l) (b l l))))) (b (b (b l l) l) (b (b l l) (b l l))))))

theorem part35 : tree (primary 12) direction 22 (L (R (L (R (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan35
  decide +kernel

private def plan36 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  l) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)))) l) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b
  (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l)))))) (b l (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) l))))

theorem part36 : tree (primary 12) direction 22 (R (R (L (R (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan36
  decide +kernel

private def plan37 : Plan :=
  l

theorem part37 : tree (primary 12) direction 24 (R (R (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan37
  decide +kernel

private def plan38 : Plan :=
  l

theorem part38 : tree (primary 12) direction 26 (R (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan38
  decide +kernel

private def plan39 : Plan :=
  l

theorem part39 : tree (primary 12) direction 28 (L (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan39
  decide +kernel

private def plan40 : Plan :=
  (b (b (b (b l l) l) (b (b l (b (b l l) (b l l))) (b l (b (b l l) l)))) (b l (b (b l l) (b l l))))

theorem part40 : tree (primary 12) direction 22 (L (L (L (L (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan40
  decide +kernel

end D13
end Segments.Subdivision
