-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D8

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan12 : Plan :=
  (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part12 : tree (primary 7) direction 20 (L (R (R (R (R (R (R (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))))) = true := by
  apply tree_of_quick plan12
  decide +kernel

private def plan13 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l
  (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) (b (b l
  l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l
  (b (b l l) l))))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l))))) (b (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))))

theorem part13 : tree (primary 7) direction 20 (R (R (R (R (R (R (R (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))))) = true := by
  apply tree_of_quick plan13
  decide +kernel

private def plan14 : Plan :=
  l

theorem part14 : tree (primary 7) direction 26 (L (R (R (L (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan14
  decide +kernel

private def plan15 : Plan :=
  l

theorem part15 : tree (primary 7) direction 24 (L (L (R (R (R (L (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan15
  decide +kernel

private def plan16 : Plan :=
  (b (b l (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b
  l (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))))

theorem part16 : tree (primary 7) direction 22 (L (L (R (L (R (R (R (L (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))))) = true := by
  apply tree_of_quick plan16
  decide +kernel

private def plan17 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l)
  (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))))) (b (b (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) (b l l))) (b l l)) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b (b (b (b (b
  l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l
  l)) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l
  (b (b l l) l)) (b l l)))))))

theorem part17 : tree (primary 7) direction 21 (L (R (L (R (L (R (R (R (L (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan17
  decide +kernel

private def plan18 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l (b l l)) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part18 : tree (primary 7) direction 21 (R (R (L (R (L (R (R (R (L (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan18
  decide +kernel

private def plan19 : Plan :=
  (b (b (b l (b (b l (b (b l l) (b l l))) (b l l))) (b l (b l l))) (b (b (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l (b (b l l) (b l l))) (b l (b
  (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l))
  (b (b l l) (b l l))))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b
  l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) l)))) (b (b (b l
  l) (b l l)) (b (b l l) (b l l)))))))

theorem part19 : tree (primary 7) direction 23 (R (R (L (R (R (R (L (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan19
  decide +kernel

private def plan20 : Plan :=
  (b l (b (b l (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b
  (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) (b l l))) (b l
  l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b l
  (b (b (b (b l l) l) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l
  l))))) (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))))))))

theorem part20 : tree (primary 7) direction 25 (R (R (R (R (L (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan20
  decide +kernel

private def plan21 : Plan :=
  (b l (b (b l (b (b l (b (b l (b (b l (b (b l (b (b l l) l)) (b l l))) (b l (b (b l l) (b l l))))) (b l
  (b (b l l) l)))) (b l l))) (b l l)))

theorem part21 : tree (primary 7) direction 29 (R (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan21
  decide +kernel

private def plan22 : Plan :=
  (b (b l (b (b (b l l) (b (b (b (b (b l l) (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b l l) (b (b l (b
  l l)) l)) (b l (b l l))) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b (b (b l l) (b l l)) l)) (b l
  (b l l)))) (b (b l l) (b l l)))) (b l (b l l)))) l)) l)) l)

theorem part22 : tree (primary 7) direction 27 (L (L (L (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan22
  decide +kernel

private def plan23 : Plan :=
  (b (b (b (b (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))))) (b (b l l) (b (b (b l
  l) (b l l)) l))) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b
  (b l l) (b (b l (b l l)) l)) (b l (b l l))) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b l l) (b l l)))))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)))

theorem part23 : tree (primary 7) direction 21 (L (L (L (L (L (L (R (L (L (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan23
  decide +kernel

end D8
end Segments.Subdivision
