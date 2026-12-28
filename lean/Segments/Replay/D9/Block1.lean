-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D9

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan1 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b l l) (b l l)) l) (b
  (b (b l l) (b l l)) l)) l)) l)

theorem part1 : tree (primary 8) direction 33 (L (L (L (L (L (L (L (L (L start))))))))) = true := by
  apply tree_of_quick plan1
  decide +kernel

private def plan2 : Plan :=
  (b (b (b l l) (b l l)) (b l (b (b (b l l) (b l l)) l)))

theorem part2 : tree (primary 8) direction 29 (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan2
  decide +kernel

private def plan3 : Plan :=
  l

theorem part3 : tree (primary 8) direction 28 (L (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan3
  decide +kernel

private def plan4 : Plan :=
  (b (b (b l (b l (b (b (b l l) (b l l)) l))) (b l (b (b (b (b (b l l) (b (b (b l (b l l)) l) (b (b (b l
  l) (b l l)) l))) (b l (b (b (b (b l l) (b l l)) (b l (b (b l (b l l)) l))) (b (b (b l l) (b l l)) (b (b
  (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))))))) l) (b (b (b l (b (b l (b (b (b (b l
  l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b l (b (b l (b (b l l) (b l l))) (b l (b l
  l)))))) (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))))) (b (b (b (b (b (b l l) (b (b l (b l
  l)) l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) l)) l) (b (b (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b
  l (b l l)) l))) (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l)
  (b (b (b l l) (b l l)) (b l (b l l)))))) l)))))) l)

theorem part4 : tree (primary 8) direction 27 (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan4
  decide +kernel

private def plan5 : Plan :=
  l

theorem part5 : tree (primary 8) direction 24 (L (L (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan5
  decide +kernel

private def plan6 : Plan :=
  (b (b l l) (b (b (b (b (b (b l (b (b l l) (b l l))) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b (b l (b l l)) l))
  l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) (b l (b l l))))) (b (b (b (b
  (b l l) l) (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b l (b (b l (b (b l l) l)) (b l
  l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b l l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))))))))

theorem part6 : tree (primary 8) direction 23 (L (R (L (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan6
  decide +kernel

private def plan7 : Plan :=
  (b l (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b
  (b l l) (b (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) l) (b (b l l) (b l l)))))))))

theorem part7 : tree (primary 8) direction 23 (R (R (L (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan7
  decide +kernel

private def plan8 : Plan :=
  (b l (b (b l (b (b l (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))))
  (b (b l l) (b (b l (b (b l l) l)) (b l l))))) (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l
  l))))))) (b l (b (b l (b (b l (b (b l l) l)) l)) l))))

theorem part8 : tree (primary 8) direction 25 (R (L (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan8
  decide +kernel

private def plan9 : Plan :=
  (b (b (b (b l (b (b l (b (b l (b l l)) l)) l)) l) (b (b (b (b (b (b (b l l) (b (b (b l l) (b l l)) l))
  l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b l (b l l)))) l) (b
  (b (b (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b l l) (b (b l (b l l)) l))) (b
  (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l))))))
  (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l
  l) (b l l))) (b l (b (b l l) (b l l)))))) (b (b (b (b l l) (b (b l (b l l)) l)) (b l (b l l))) (b (b (b
  (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l)))))) (b l (b (b
  (b l l) (b l l)) l)))) l)) l)

theorem part9 : tree (primary 8) direction 25 (L (R (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan9
  decide +kernel

private def plan10 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l (b (b l l) l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b l l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b l l)) (b l l)) (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))) (b (b (b (b (b l (b l l)) l)
  (b (b (b l l) (b l l)) l)) (b l (b l l))) (b (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) (b
  (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b l l) (b l l)))) (b (b l l) (b l l)))))

theorem part10 : tree (primary 8) direction 21 (L (L (L (L (R (R (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan10
  decide +kernel

private def plan11 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l
  l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b (b (b l l) (b l l))
  (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))))) (b (b (b l (b (b l l) (b l l))) (b l (b (b l
  l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))))

theorem part11 : tree (primary 8) direction 20 (L (R (L (L (L (R (R (R (R (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))))) = true := by
  apply tree_of_quick plan11
  decide +kernel

end D9
end Segments.Subdivision
