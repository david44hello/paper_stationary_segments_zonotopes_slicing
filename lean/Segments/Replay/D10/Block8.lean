-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D10

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan59 : Plan :=
  (b (b (b (b l l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b (b (b l l) (b l l)) l)) (b l (b l
  l)))) l)) l) (b (b (b (b (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l)))) (b (b l l) (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l)
  (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))))) (b (b l l) (b (b (b l
  l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b
  l l) l)))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))))) (b l (b (b l (b (b l (b l l)) l)) l))))

theorem part59 : tree (primary 9) direction 26 (R (L (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan59
  decide +kernel

private def plan60 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) l)) (b l l)) (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))))) (b (b (b l (b (b l l) l)) (b l l))
  (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l l))) (b (b (b l l) l) (b (b l l) (b l
  l))))))

theorem part60 : tree (primary 9) direction 26 (L (R (L (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan60
  decide +kernel

private def plan61 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l
  l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b l (b l l))) (b (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l))
  (b l (b l l)))))))

theorem part61 : tree (primary 9) direction 25 (L (R (R (L (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan61
  decide +kernel

private def plan62 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l
  l) l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))))
  (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l
  l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part62 : tree (primary 9) direction 25 (R (R (R (L (R (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan62
  decide +kernel

private def plan63 : Plan :=
  (b l (b (b (b (b l (b (b l (b l l)) l)) l) (b (b (b (b (b l l) (b (b (b l l) (b l l)) l)) l) (b (b (b
  (b (b l l) (b l l)) (b l (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b l (b l
  l)) l)))) l)) l))

theorem part63 : tree (primary 9) direction 28 (R (R (R (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan63
  decide +kernel

private def plan64 : Plan :=
  l

theorem part64 : tree (primary 9) direction 32 (R (R (L (L (L (L (L (L (L (L start)))))))))) = true := by
  apply tree_of_quick plan64
  decide +kernel

private def plan65 : Plan :=
  l

theorem part65 : tree (primary 9) direction 34 (R (L (L (L (L (L (L (L start)))))))) = true := by
  apply tree_of_quick plan65
  decide +kernel

private def plan66 : Plan :=
  (b l l)

theorem part66 : tree (primary 9) direction 30 (L (L (L (L (L (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply tree_of_quick plan66
  decide +kernel

private def plan67 : Plan :=
  (b (b (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l l))) (b l (b (b l l) (b l l)))) (b (b
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b
  (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b (b l l) (b (b l l) (b l
  l))) (b l l))))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l
  l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b (b (b l (b (b l l) (b l
  l))) l) (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l
  l))))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))

theorem part67 : tree (primary 9) direction 28 (L (L (R (L (L (L (L (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan67
  decide +kernel

private def plan68 : Plan :=
  (b (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b (b l l) (b
  l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l)
  (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b l l) (b l l)) l) (b (b (b (b (b l
  l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) (b (b l l) (b l l))))) (b (b (b (b (b l (b l l))
  (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) l)))) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l
  l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l))) (b (b (b l (b (b l l) l)) (b l l)) (b
  (b (b (b l l) (b l l)) (b l l)) (b l (b (b l l) l))))))) (b (b l l) (b (b (b (b (b l l) (b l l)) l) (b
  (b (b l l) (b l l)) (b l (b l l)))) l)))

theorem part68 : tree (primary 9) direction 27 (L (R (L (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan68
  decide +kernel

private def plan69 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b (b
  (b l l) (b l l)) (b (b l l) (b l l))) (b (b l l) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b l (b l l)) l) (b (b (b l l) (b l l))
  (b l (b l l))))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))))

theorem part69 : tree (primary 9) direction 27 (R (R (L (R (L (L (L (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan69
  decide +kernel

end D10
end Segments.Subdivision
