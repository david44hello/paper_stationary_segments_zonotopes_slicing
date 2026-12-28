-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D17

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def plan19 : Plan :=
  (b (b l (b (b l (b (b (b (b l (b (b l (b l l)) l)) l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b
  l l)) l)) l)) l)) l)) l)

theorem part19 : tree (primary 16) direction 27 (L (R (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))) = true := by
  apply tree_of_quick plan19
  decide +kernel

private def plan20 : Plan :=
  (b (b (b (b (b (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l
  l)))) l) (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b l l) (b l l)) l) (b (b
  (b l l) (b l l)) l)))) l) (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) (b l l)) (b (b l l) (b l l)))
  (b (b (b l l) (b l l)) (b (b l l) (b l l))))) (b (b (b l l) l) (b (b l (b (b l l) (b l l))) (b l (b (b
  l l) (b l l)))))) (b l (b (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l)) l)))) l)

theorem part20 : tree (primary 16) direction 25 (L (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan20
  decide +kernel

private def plan21 : Plan :=
  (b (b (b (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b (b (b (b (b (b l l) (b l l)) (b (b
  l l) (b l l))) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) l) (b (b (b l (b (b l l) (b l l))) (b l (b
  (b l l) l))) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) l))))) (b l (b (b (b (b l l) (b l l))
  (b (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b (b (b l l) l) (b (b l l) (b l l))))) (b (b (b l l) (b
  l l)) (b (b l (b (b l l) (b l l))) (b l (b (b l l) l))))))) (b l (b (b (b (b l (b l l)) l) (b (b (b (b
  (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l l)))) l)) l)))

theorem part21 : tree (primary 16) direction 25 (R (L (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan21
  decide +kernel

private def plan22 : Plan :=
  l

theorem part22 : tree (primary 16) direction 26 (R (R (R (L (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))))) = true := by
  apply tree_of_quick plan22
  decide +kernel

private def plan23 : Plan :=
  l

theorem part23 : tree (primary 16) direction 28 (L (R (L (L (L (R (L (L (L (L (L (L (L (L start)))))))))))))) = true := by
  apply tree_of_quick plan23
  decide +kernel

private def plan24 : Plan :=
  (b (b (b l (b (b l (b (b l l) (b l l))) (b l (b (b l l) (b l l))))) (b l (b (b l l) l))) (b (b (b (b (b
  (b (b (b l l) (b l l)) (b (b l l) (b l l))) (b l (b (b l l) (b l l)))) (b l (b (b l (b l l)) l))) (b (b
  (b l (b (b l l) (b l l))) (b l l)) (b (b (b (b l l) (b l l)) l) (b (b (b l l) (b l l)) (b l (b l
  l)))))) l) (b (b (b (b (b l l) (b l l)) (b (b (b (b l l) l) (b (b l l) (b l l))) (b l (b (b l l) (b l
  l))))) (b (b (b l l) l) (b (b l l) (b l l)))) (b (b (b l (b (b (b l l) (b l l)) l)) l) (b (b (b (b (b l
  l) (b l l)) l) (b (b (b l l) (b l l)) (b (b l l) (b l l)))) l)))))

theorem part24 : tree (primary 16) direction 25 (L (L (L (R (R (L (L (L (R (L (L (L (L (L (L (L (L start))))))))))))))))) = true := by
  apply tree_of_quick plan24
  decide +kernel

end D17
end Segments.Subdivision
