-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D12

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan17 : Plan :=
  (b l (b (b l (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))) (b (b (b (b l (b (b l l) (b l l)))
  (b l (b (b l l) l))) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l)
  (b l l))))) (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l
  l)) (b (b l l) (b l l))))))) (b l (b (b (b (b l l) (b l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l
  l) (b l l))))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))))) (b l (b (b l (b (b (b (b l l) l) (b (b l
  l) (b l l))) (b l (b (b l l) (b l l))))) (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l
  l)))))))))

theorem part17 : tree (primary 11) direction 23 (R (R (L (R (R (L (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan17
  decide +kernel

private def plan18 : Plan :=
  (b l (b (b l (b (b l (b (b l (b (b l l) l)) l)) l)) l))

theorem part18 : tree (primary 11) direction 25 (R (R (R (L (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan18
  decide +kernel

private def plan19 : Plan :=
  l

theorem part19 : tree (primary 11) direction 27 (L (R (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan19
  decide +kernel

private def plan20 : Plan :=
  (b (b l (b (b l (b (b (b (b l (b l l)) l) (b (b (b l l) (b (b (b l l) (b l l)) l)) l)) l)) l)) l)

theorem part20 : tree (primary 11) direction 23 (L (L (L (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))) = true := by
  apply tree_of_quick plan20
  decide +kernel

private def plan21 : Plan :=
  (b (b (b (b (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) (b l (b l l))) (b (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b
  l l)))) l) (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b
  l l)))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l))) (b (b (b (b (b l l) (b l l)) (b (b l
  l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) (b (b l l) (b l
  l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b l (b (b (b l l) (b l l)) l)))) l)

theorem part21 : tree (primary 11) direction 21 (L (L (R (L (L (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))) = true := by
  apply tree_of_quick plan21
  decide +kernel

private def plan22 : Plan :=
  (b (b (b (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l))
  (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l (b (b l l) l)) (b l l))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))))) (b (b (b
  (b (b l (b l l)) l) (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b l l) (b l l)) (b l (b l l))) (b (b (b
  l l) (b l l)) (b (b l l) (b l l)))) (b (b l l) (b l l)))))

theorem part22 : tree (primary 11) direction 19 (L (L (R (L (R (L (L (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))))))))) = true := by
  apply tree_of_quick plan22
  decide +kernel

end D12
end Segments.Subdivision
