-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourQuick

@[expose] public section
noncomputable section
namespace Segments.Subdivision
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace D4
open Four.Short

private def plan15 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2
  (i (i (i h5 h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s
  2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))))) (o (o (o
  (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i
  (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))) (o (s 2 (i
  (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))))))

theorem part15 : tree Four.pass direction 27 (R (R (R (L (R (R (R (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan15
  decide +kernel

private def plan16 : Four.Guide :=
  (o (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 (s 2
  (i h4 h2))) (o (s 2 (i h4 h2)) (s 2 (i h4 h2)))))) (o (o (o (o w2 (s 2 (i h4 h2))) (o (s 2 (i h4 h2))
  (s 2 (i h4 h2)))) (o (o (s 2 (i h4 h2)) (s 2 h4)) (o (s 2 (i h4 h2)) (s 2 (i h4 h2))))) (o (o (o (s 2
  (i h4 h2)) (s 2 (i h4 h2))) (o (s 2 (i h4 h2)) (s 2 (i h4 h2)))) (o (o (s 2 (i h4 h2)) (s 2 (i h4 h2)))
  (o (s 2 (i h4 h2)) (s 2 (i h4 h2))))))) (o (o (o (o (o w2 (s 2 (i h4 h2))) (o (s 2 (i (i h4 h2) h2)) (s
  2 (i h4 h2)))) (o (o (s 2 (i h4 h2)) (s 2 (i h4 h2))) (o (s 2 (i h4 h2)) (s 2 (i h4 h2))))) (o (o (o (s
  2 (i (i h4 h2) h2)) (s 2 (i (i h4 h2) h2))) (o (s 2 (i (i h4 h2) h2)) (s 2 (i (i h4 h2) h2)))) (o (o (s
  2 (i h4 h2)) (s 2 (i h4 h2))) (o (s 2 (i (i h4 h2) h2)) (s 2 (i h4 h2)))))) (o (o (o (o (s 2 (i h4 h2))
  (s 2 (i h4 h2))) (o (s 2 (i h4 h2)) (s 2 (i h4 h2)))) (o (o (s 2 (i h4 h2)) (s 2 (i h4 h2))) (o (s 2 (i
  h4 h2)) (s 2 (i h4 h2))))) (o (o (o (s 2 (i h4 h2)) (s 2 (i h4 h2))) (o (s 2 (i h4 h2)) (s 2 (i h4
  h2)))) (o (o (s 2 (i h4 h2)) (s 2 (i h4 h2))) (o (s 2 (i h4 h2)) (s 2 (i h4 h2))))))))

theorem part16 : tree Four.pass direction 28 (L (L (R (R (R (R (L (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan16
  decide +kernel

private def plan17 : Four.Guide :=
  (o (o (o (o (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2
  h4)))) (o (o (o (s 2 (i h4 h2)) (s 2 h4)) (o (s 2 (i h4 h2)) (s 2 (i h4 h2)))) (o (o (s 2 h4) (s 2 h4))
  (o (s 2 h4) (s 2 h4))))) (o (o (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (s 2 h4) (o (s 2
  h4) (s 2 h4))) (o (s 2 h4) (o (s 2 h4) (s 2 h4))))) (o (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4)))
  (o (o (s 2 h4) (o (s 2 h4) (s 2 h4))) (o (s 2 h4) (s 3 h4)))))) (o (o (o (o (o (s 2 (i h4 h2)) (s 2 (i
  h4 h2))) (o (s 2 (i h4 h2)) (s 2 (i h4 h2)))) (o (o (s 2 (i h4 h2)) (s 2 h4)) (o (s 2 (i h4 h2)) (s 2
  (i h4 h2))))) (o (o (o (s 2 (i h4 h2)) (s 2 (i h4 h2))) (o (s 2 (i h4 h2)) (s 2 (i h4 h2)))) (o (o (s 2
  (i h4 h2)) (s 2 (i h4 h2))) (o (s 2 (i h4 h2)) (s 2 (i h4 h2)))))) (o (o (o (o (s 2 h4) (s 2 h4)) (o (s
  2 h4) (s 2 h4))) (o (o (s 2 h4) (s 3 h4)) (o (s 2 h4) (s 3 h4)))) (o (o (o (s 2 (i h4 h4)) (s 2 (i h4
  h4))) (o (s 2 (i h4 h4)) (s 2 (i h4 h4)))) (o (o (s 2 h4) (s 3 h4)) (o (s 2 (i h4 h4)) (s 2 (i h4
  h4))))))))

theorem part17 : tree Four.pass direction 28 (R (L (R (R (R (R (L (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan17
  decide +kernel

private def plan18 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i h4 h2) h2)) (s 2 (i (i h4 h2) h2))) (o (s 2 (i (i h4 h2) h2)) (s 2 (i (i h4
  h2) h2)))) (o (o (s 2 (i (i h4 h2) h2)) (s 2 (i (i h4 h2) h2))) (o (s 2 (i (i h4 h2) h2)) (s 2 (i (i h4
  h2) h2))))) (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i h4 h2) h2))) (o (s 2 (i (i (i h4 h2) h2)
  h2)) (s 2 (i (i (i h4 h4) h2) h2)))) (o (o (s 2 (i (i h4 h2) h2)) (s 2 (i (i h4 h2) h2))) (o (s 2 (i (i
  h4 h2) h2)) (s 2 (i (i h4 h2) h2)))))) (o (o (o (o (s 2 (i (i h4 h2) h2)) (s 2 (i h4 h2))) (o (s 2 (i
  (i h4 h2) h2)) (s 2 (i (i h4 h2) h2)))) (o (o (s 2 (i h4 h2)) (s 2 (i h4 h2))) (o (s 2 (i h4 h2)) (s 2
  (i h4 h2))))) (o (o (o (s 2 (i (i h4 h2) h2)) (s 2 (i (i h4 h2) h2))) (o (s 2 (i (i h4 h2) h2)) (s 2 (i
  (i h4 h2) h2)))) (o (o (s 2 (i (i h4 h4) h2)) (s 2 (i (i h4 h4) h2))) (o (s 2 (i (i h4 h4) h2)) (s 2 (i
  (i h4 h4) h2)))))))

theorem part18 : tree Four.pass direction 27 (L (L (R (R (R (R (R (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan18
  decide +kernel

private def plan19 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))) (o (s 2 (i (i (i h4 h4) h2)
  h2)) (s 2 (i (i (i h4 h4) h2) h2)))) (o (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2)))
  (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))))) (o (o (o (s 2 (i (i (i h4 h4) h2)
  h2)) (s 2 (i (i (i h4 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2)))) (o
  (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))) (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2
  (i (i (i h4 h4) h2) h2)))))) (o (o (o (o (s 2 (i (i h4 h2) h2)) (s 2 (i (i h4 h4) h2))) (o (s 2 (i (i
  (i h4 h4) h2) h2)) (s 2 (i (i h4 h4) h2)))) (o (o (s 2 (i (i h4 h4) h2)) (s 2 (i (i h4 h4) h2))) (o (s
  2 (i (i h4 h4) h2)) (s 2 (i (i h4 h4) h2))))) (o (o (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4
  h4) h4) h2))) (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2)))) (o (o (s 2 (i (i (i h4
  h4) h4) h2)) (s 2 (i (i h4 h4) h2))) (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4)
  h2)))))))

theorem part19 : tree Four.pass direction 27 (R (L (R (R (R (R (R (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan19
  decide +kernel

private def plan20 : Four.Guide :=
  (o (o (o (o (o (s 2 (i h4 h2)) (s 2 (i h4 h2))) (o (s 2 (i h4 h2)) (s 2 (i h4 h2)))) (o (o (s 2 (i h4
  h2)) (s 2 (i h4 h2))) (o (s 2 (i h4 h2)) (s 2 (i h4 h4))))) (o (o (o (s 2 (i h4 h2)) (s 2 (i h4 h2)))
  (o (s 2 (i (i h4 h4) h2)) (s 2 (i (i h4 h4) h2)))) (o (o (s 2 (i h4 h2)) (s 2 (i h4 h4))) (o (s 2 (i h4
  h2)) (s 2 (i h4 h4)))))) (o (o (o (o (s 2 (i h4 h4)) (s 2 (i h4 h4))) (o (s 2 (i h4 h4)) (s 2 (i h4
  h4)))) (o (o (s 2 (i h4 h4)) (s 2 (i h4 h4))) (o (s 2 (i h4 h4)) (s 2 (i h4 h4))))) (o (o (o (s 2 (i h4
  h4)) (s 2 (i h4 h4))) (o (s 2 (i h4 h4)) (s 2 (i h4 h4)))) (o (o (s 2 (i h4 h4)) (s 2 (i h4 h4))) (o (s
  2 (i h4 h4)) (s 2 (i h4 h4)))))))

theorem part20 : tree Four.pass direction 27 (L (R (R (R (R (R (R (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan20
  decide +kernel

private def plan21 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i h4 h4) h2)) (s 2 (i (i h4 h4) h2))) (o (s 2 (i (i h4 h4) h2)) (s 2 (i (i h4
  h4) h2)))) (o (o (s 2 (i (i h4 h4) h2)) (s 2 (i (i h4 h4) h4))) (o (s 2 (i (i h4 h4) h4)) (s 2 (i (i h4
  h4) h4))))) (o (o (o (s 2 (i (i h4 h4) h2)) (s 2 (i (i h4 h4) h2))) (o (s 2 (i (i (i h4 h4) h4) h2)) (s
  2 (i (i (i h4 h4) h4) h2)))) (o (o (s 2 (i (i h4 h4) h4)) (s 2 (i (i h4 h4) h4))) (o (s 2 (i (i h4 h4)
  h4)) (s 2 (i (i h4 h4) h4)))))) (o (o (o (o (s 2 (i (i h4 h4) h4)) (s 2 (i (i h4 h4) h4))) (o (s 2 (i
  (i h4 h4) h4)) (s 2 (i (i h4 h4) h4)))) (o (o (s 2 (i (i h4 h4) h4)) (s 2 (i h4 h4))) (o (s 2 (i (i h4
  h4) h4)) (s 2 (i (i h4 h4) h4))))) (o (o (o (s 2 (i (i h4 h4) h4)) (s 2 (i (i h4 h4) h4))) (o (s 2 (i
  (i h4 h4) h4)) (s 2 (i (i h4 h4) h4)))) (o (o (s 2 (i (i h4 h4) h4)) (s 2 (i (i h4 h4) h4))) (o (s 2 (i
  (i h4 h4) h4)) (s 2 (i (i h4 h4) h4)))))))

theorem part21 : tree Four.pass direction 27 (R (R (R (R (R (R (R (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan21
  decide +kernel

private def plan22 : Four.Guide :=
  (o (o (o p p) (o (o (o (o (o (o p (o p p)) p) (o (o (o (o (o p p) (o p p)) (o p (o p p))) (o (o (o p p)
  (o p p)) (o (o p p) (o p w2)))) (o (o p p) (o (o p (o p p)) p)))) (o p (o (o p (o p p)) p))) (o (o (o
  (o (o (o (o p w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2
  w2)))) (o (o (o (o w2 p) (o w2 w2)) (o (o p p) (o w2 p))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w3) (o w3
  w3))))) (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2
  w2) (o w2 (o w2 w2))))) (o (o (o (o w2 w3) (o w2 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o (o w2
  w2) w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o p (o p p)) p) (o (o (o w3 p) (o w3 w3)) (o w3 (o w3
  p)))) (o (o p p) (o w3 p))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3)
  (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o w3 w3) (o (o w3 (o w3 w3)) w3)))))) (o p (o (o (o (o p (o p
  p)) p) (o (o (o w3 p) (o w3 w3)) (o (o p p) (o w3 p)))) (o p (o (o p (o p p)) p)))))) (o p (o (o p (o p
  p)) p)))

theorem part22 : tree Four.pass direction 33 (L (R (R (L (L (L (L (L (L start))))))))) = true := by
  apply Four.tree_of_quick plan22
  decide +kernel

end D4
end Segments.Subdivision
