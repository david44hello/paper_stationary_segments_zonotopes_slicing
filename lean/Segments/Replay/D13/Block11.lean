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

private def plan60 : Plan :=
  (b (b (b (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) l) (b (b (b (b (b l l)
  (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b (b (b l l) (b
  l l)) l)))) l) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l)
  l)) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))))) (b (b (b l (b l l)) l) (b (b (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) l))))

theorem part60 : tree (primary 12) direction 24 (R (L (R (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start)))))))))))))))))) = true := by
  apply tree_of_quick plan60
  decide +kernel

private def plan61 : Plan :=
  (b (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b
  (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))
  (b (b l l) (b l l))) (b (b (b (b l l) (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l l) (b l
  l)) l) (b (b (b l l) (b l l)) l))))) (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l
  l)))) (b (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b l l)) (b l (b (b l l) l)))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l)))))))

theorem part61 : tree (primary 12) direction 25 (R (R (L (R (L (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan61
  decide +kernel

private def plan62 : Plan :=
  (b l (b (b (b (b l (b (b l l) l)) l) (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b
  l l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l
  l))))) (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))))))

theorem part62 : tree (primary 12) direction 27 (R (R (L (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan62
  decide +kernel

private def plan63 : Plan :=
  (b l (b (b l (b (b l (b (b l l) l)) l)) l))

theorem part63 : tree (primary 12) direction 29 (R (L (R (L (R (L (L (L (L (L (L (L (L start))))))))))))) = true := by
  apply tree_of_quick plan63
  decide +kernel

private def plan64 : Plan :=
  (b (b l (b (b (b (b l (b (b l (b l l)) l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b
  (b l l) (b l l)))) l)) l)) l)

theorem part64 : tree (primary 12) direction 27 (L (L (L (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan64
  decide +kernel

private def plan65 : Plan :=
  (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b
  (b (b l (b l l)) l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b
  (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b
  l l)) (b (b l l) (b l l)))))) (b l (b (b l (b (b l (b l l)) l)) l)))

theorem part65 : tree (primary 12) direction 25 (L (L (R (L (L (R (R (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan65
  decide +kernel

end D13
end Segments.Subdivision
