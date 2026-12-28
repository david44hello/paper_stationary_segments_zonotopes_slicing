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

private def plan549 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part549 : tree Four.pass direction 22 (L (R (R (R (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan549
  decide +kernel

private def plan550 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part550 : tree Four.pass direction 22 (R (R (R (R (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan550
  decide +kernel

private def plan551 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part551 : tree Four.pass direction 22 (L (L (L (L (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan551
  decide +kernel

private def plan552 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part552 : tree Four.pass direction 22 (R (L (L (L (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan552
  decide +kernel

private def plan553 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part553 : tree Four.pass direction 22 (L (R (L (L (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan553
  decide +kernel

private def plan554 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part554 : tree Four.pass direction 22 (R (R (L (L (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan554
  decide +kernel

private def plan555 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part555 : tree Four.pass direction 22 (L (L (R (L (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan555
  decide +kernel

private def plan556 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part556 : tree Four.pass direction 22 (R (L (R (L (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan556
  decide +kernel

private def plan557 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part557 : tree Four.pass direction 22 (L (R (R (L (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan557
  decide +kernel

private def plan558 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part558 : tree Four.pass direction 22 (R (R (R (L (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan558
  decide +kernel

private def plan559 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part559 : tree Four.pass direction 22 (L (L (L (R (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan559
  decide +kernel

end D4
end Segments.Subdivision
