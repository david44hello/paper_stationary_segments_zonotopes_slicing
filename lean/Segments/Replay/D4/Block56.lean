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

private def plan604 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5
  h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i
  h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))))))

theorem part604 : tree Four.pass direction 22 (R (L (R (L (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan604
  decide +kernel

private def plan605 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))))
  (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3)
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 (i h5 h5)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i
  h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))))))

theorem part605 : tree Four.pass direction 22 (L (R (R (L (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan605
  decide +kernel

private def plan606 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3)
  h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 (i
  h5 h3))) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))))) (o (o (o (s
  3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))))))

theorem part606 : tree Four.pass direction 22 (R (R (R (L (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan606
  decide +kernel

private def plan607 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3)
  h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5
  h5)) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5
  h5)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)
  h3))))))

theorem part607 : tree Four.pass direction 22 (L (L (L (R (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan607
  decide +kernel

private def plan608 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3)
  h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s
  3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i
  (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s
  3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))))))

theorem part608 : tree Four.pass direction 22 (R (L (L (R (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan608
  decide +kernel

private def plan609 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i
  (i h5 h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i
  (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3)
  h3))))))

theorem part609 : tree Four.pass direction 22 (L (R (L (R (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan609
  decide +kernel

private def plan610 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h5)
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i
  (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3))
  h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3)
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3)))) (o
  (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i
  h5 h3) h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3) h3) h3)
  h3))))))

theorem part610 : tree Four.pass direction 22 (R (R (L (R (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan610
  decide +kernel

private def plan611 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i
  (i h5 h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i
  h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3)
  h3))))))

theorem part611 : tree Four.pass direction 22 (L (L (R (R (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan611
  decide +kernel

private def plan612 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5
  h5) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i
  (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h3) h3) h3)))))

theorem part612 : tree Four.pass direction 21 (L (R (L (R (R (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan612
  decide +kernel

end D4
end Segments.Subdivision
