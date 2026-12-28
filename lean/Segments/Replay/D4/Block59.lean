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

private def plan633 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part633 : tree Four.pass direction 23 (L (R (R (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan633
  decide +kernel

private def plan634 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part634 : tree Four.pass direction 23 (R (R (R (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan634
  decide +kernel

private def plan635 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part635 : tree Four.pass direction 22 (L (L (L (L (L (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan635
  decide +kernel

private def plan636 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part636 : tree Four.pass direction 22 (R (L (L (L (L (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan636
  decide +kernel

private def plan637 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i (i h5
  h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i (i
  h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4))))))

theorem part637 : tree Four.pass direction 22 (L (R (L (L (L (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan637
  decide +kernel

private def plan638 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4))))
  (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h4))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h3)
  h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i
  (i h5 h3) h3) h3) h3) h3) h4))))))

theorem part638 : tree Four.pass direction 22 (R (R (L (L (L (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan638
  decide +kernel

private def plan639 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3)
  h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4))))))

theorem part639 : tree Four.pass direction 22 (L (L (R (L (L (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan639
  decide +kernel

private def plan640 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)))) (o (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))) (o (s 2
  (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))))) (o
  (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h3))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3)
  h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3)
  h3) h3) h3) h3) h3))))))

theorem part640 : tree Four.pass direction 22 (R (L (R (L (L (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan640
  decide +kernel

private def plan641 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3)
  h3) h3) h4))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))
  (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))))))

theorem part641 : tree Four.pass direction 22 (L (R (R (L (L (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan641
  decide +kernel

private def plan642 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))
  (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))))))

theorem part642 : tree Four.pass direction 22 (R (R (R (L (L (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan642
  decide +kernel

end D4
end Segments.Subdivision
