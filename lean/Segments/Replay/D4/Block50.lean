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

private def plan538 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part538 : tree Four.pass direction 22 (R (R (L (L (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan538
  decide +kernel

private def plan539 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3)
  h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s
  2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i
  (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5
  h5) h3) h3) h3) h4))))))

theorem part539 : tree Four.pass direction 22 (L (L (R (L (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan539
  decide +kernel

private def plan540 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part540 : tree Four.pass direction 22 (R (L (R (L (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan540
  decide +kernel

private def plan541 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part541 : tree Four.pass direction 22 (L (R (R (L (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan541
  decide +kernel

private def plan542 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part542 : tree Four.pass direction 22 (R (R (R (L (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan542
  decide +kernel

private def plan543 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part543 : tree Four.pass direction 22 (L (L (L (R (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan543
  decide +kernel

private def plan544 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part544 : tree Four.pass direction 22 (R (L (L (R (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan544
  decide +kernel

private def plan545 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part545 : tree Four.pass direction 22 (L (R (L (R (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan545
  decide +kernel

private def plan546 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part546 : tree Four.pass direction 22 (R (R (L (R (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan546
  decide +kernel

private def plan547 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part547 : tree Four.pass direction 22 (L (L (R (R (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan547
  decide +kernel

private def plan548 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part548 : tree Four.pass direction 22 (R (L (R (R (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan548
  decide +kernel

end D4
end Segments.Subdivision
