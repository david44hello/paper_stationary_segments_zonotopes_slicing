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

private def plan560 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part560 : tree Four.pass direction 22 (R (L (L (R (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan560
  decide +kernel

private def plan561 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3)
  h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))))))

theorem part561 : tree Four.pass direction 22 (L (R (L (R (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan561
  decide +kernel

private def plan562 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)))) (o (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))) (o (s 2
  (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))))) (o
  (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h3))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3)
  h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i h5
  h5)) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))))

theorem part562 : tree Four.pass direction 22 (R (R (L (R (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan562
  decide +kernel

private def plan563 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))
  (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))))))

theorem part563 : tree Four.pass direction 22 (L (L (R (R (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan563
  decide +kernel

private def plan564 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i
  (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))) (o (s 3
  (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3)
  h3) h3))))))

theorem part564 : tree Four.pass direction 22 (R (L (R (R (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan564
  decide +kernel

private def plan565 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3)
  h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i h5
  h5)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i (i h5 h5) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 (i h5 h5)) h3)
  h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3))))))

theorem part565 : tree Four.pass direction 22 (L (R (R (R (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan565
  decide +kernel

private def plan566 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5
  h5)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3)
  h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  (i h5 h3) h3) h3) h3) h3) h3))))))

theorem part566 : tree Four.pass direction 22 (R (R (R (R (R (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan566
  decide +kernel

private def plan567 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part567 : tree Four.pass direction 22 (L (L (L (L (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan567
  decide +kernel

private def plan568 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part568 : tree Four.pass direction 22 (R (L (L (L (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan568
  decide +kernel

private def plan569 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h5) h3) h3) h3) h3))))))

theorem part569 : tree Four.pass direction 22 (L (R (L (L (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan569
  decide +kernel

private def plan570 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))) (o (o (s 3
  (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i
  (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))))))

theorem part570 : tree Four.pass direction 22 (R (R (L (L (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan570
  decide +kernel

end D4
end Segments.Subdivision
