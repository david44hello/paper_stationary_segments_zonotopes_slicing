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

private def plan643 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h4))) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))) (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h4))) (o w3 (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i
  (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i
  (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4))))) (o (o (o w3 w3)
  (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part643 : tree Four.pass direction 24 (L (R (L (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan643
  decide +kernel

private def plan644 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o w3 (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o w3
  w3)) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3)
  h3) h3))) (o w3 w3))))

theorem part644 : tree Four.pass direction 22 (L (L (R (R (L (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan644
  decide +kernel

private def plan645 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o w3 (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o
  (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3))) (o (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3) h3))))))

theorem part645 : tree Four.pass direction 22 (R (L (R (R (L (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan645
  decide +kernel

private def plan646 : Four.Guide :=
  (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))))

theorem part646 : tree Four.pass direction 23 (R (R (R (L (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan646
  decide +kernel

private def plan647 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3)
  h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5
  h5) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))
  (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))))))

theorem part647 : tree Four.pass direction 22 (L (L (L (L (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan647
  decide +kernel

private def plan648 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))
  (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))))))

theorem part648 : tree Four.pass direction 22 (R (L (L (L (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan648
  decide +kernel

private def plan649 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))
  (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))))))

theorem part649 : tree Four.pass direction 22 (L (R (L (L (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan649
  decide +kernel

private def plan650 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))
  (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3))))))

theorem part650 : tree Four.pass direction 22 (R (R (L (L (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan650
  decide +kernel

private def plan651 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))
  (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))))))

theorem part651 : tree Four.pass direction 22 (L (L (R (L (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan651
  decide +kernel

private def plan652 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3))))))

theorem part652 : tree Four.pass direction 22 (R (L (R (L (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan652
  decide +kernel

private def plan653 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i
  h5 h5) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i (i h5 h5)
  h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i
  (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)))) (o
  (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))))))

theorem part653 : tree Four.pass direction 22 (L (R (R (L (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan653
  decide +kernel

end D4
end Segments.Subdivision
