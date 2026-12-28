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

private def plan571 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part571 : tree Four.pass direction 22 (L (L (R (L (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan571
  decide +kernel

private def plan572 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h5) h3) h3) h3) h3))))))

theorem part572 : tree Four.pass direction 22 (R (L (R (L (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan572
  decide +kernel

private def plan573 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3)
  h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i h5 h5) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5
  h5) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3)
  h3))))))

theorem part573 : tree Four.pass direction 22 (L (R (R (L (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan573
  decide +kernel

private def plan574 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h5)) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3))))))

theorem part574 : tree Four.pass direction 22 (R (R (R (L (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan574
  decide +kernel

private def plan575 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3))
  (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3))))))

theorem part575 : tree Four.pass direction 22 (L (L (L (R (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan575
  decide +kernel

private def plan576 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i
  (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i
  (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3))) (o (s 3 (i (i
  (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3))))))

theorem part576 : tree Four.pass direction 22 (R (L (L (R (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan576
  decide +kernel

private def plan577 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i
  h5 h5)) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5
  (i h5 h3)) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3)
  h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part577 : tree Four.pass direction 22 (L (R (L (R (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan577
  decide +kernel

private def plan578 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3))))) (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o
  (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part578 : tree Four.pass direction 22 (R (R (L (R (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan578
  decide +kernel

private def plan579 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3))))
  (o (o (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3)
  h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  h5 (i h5 h3)) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i h5 (i h5 h3)) h3) h3) h3) h3))))))

theorem part579 : tree Four.pass direction 22 (L (L (R (R (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan579
  decide +kernel

private def plan580 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5
  (i h5 h3)) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3))))))

theorem part580 : tree Four.pass direction 22 (R (L (R (R (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan580
  decide +kernel

private def plan581 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o
  (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i
  (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part581 : tree Four.pass direction 22 (L (R (R (R (L (L (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan581
  decide +kernel

end D4
end Segments.Subdivision
