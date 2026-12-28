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

private def plan623 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5
  (i h5 (i h5 h3))) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5
  (i h5 h3))) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)
  h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i
  (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5
  (i (i h5 h3) h3))) h3)) h3) h3) h3) h3) h3))))))

theorem part623 : tree Four.pass direction 22 (L (L (R (L (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan623
  decide +kernel

private def plan624 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5
  (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3)
  h3) h3) h3) h3)))))

theorem part624 : tree Four.pass direction 21 (L (R (L (R (L (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan624
  decide +kernel

private def plan625 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3) h3))) (o (s 3
  (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5
  (i h5 h3)) h3)) h3) h3) h3) h3) h3))))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i (i h5 (i (i h5 (i
  h5 h5)) h3)) h3)) h3)) h3) h3) h3) h3) h3)) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3
  (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5
  (i (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3))
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3)) h3)
  h3) h3) h3) h3))))))

theorem part625 : tree Four.pass direction 21 (R (R (L (R (L (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan625
  decide +kernel

private def plan626 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 (i (i h5 (i h5 (i (i h5 h3) h3))) h3)) h3) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i (i
  h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i
  h5 h5) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3))
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3)) h3) h3) h3) h3) h3))))))

theorem part626 : tree Four.pass direction 21 (L (L (R (R (L (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan626
  decide +kernel

private def plan627 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i (i
  h5 h3) h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) (i (i (i h5 h3) h3)
  h3)) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) (i (i (i h5 h3) h3)
  h3)) h3)) h3) h3) h3) h3) h3)) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (s 3 (i (i (i (i (i (i h5
  (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3)) h3) h3) h3) h3) h3)) (o w3 w3)) (o (o w3 w3) (o w3 w3)))
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part627 : tree Four.pass direction 21 (R (L (R (R (L (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan627
  decide +kernel

private def plan628 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i
  (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) (i (i (i h5 h3) h3)
  h3)) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) (i (i (i h5 h3) h3)
  h3)) h3)) h3) h3) h3) h3) h3)) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (s 3 (i (i (i (i (i (i h5
  (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3)) h3) h3) h3) h3) h3)) (o w3 w3)) (o (o w3 w3) (o w3 w3)))
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part628 : tree Four.pass direction 22 (R (R (R (L (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan628
  decide +kernel

private def plan629 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 (i (i h5 (i (i h5 (i h5 h5)) h3)) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5
  (i (i (i h5 h5) h3) h3)) h3)) h3) h3) h3) h3) h3)) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3))
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3))))) (o
  (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i
  h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i
  (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h3)
  h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3) h3))))))

theorem part629 : tree Four.pass direction 21 (L (L (L (L (R (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan629
  decide +kernel

private def plan630 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5
  (i (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 (i h5 h5)) h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i
  (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i
  h5 (i h5 h3)) h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h3))
  h3) h3)) h3) h3) h3) h3) h3)) (o w3 w3)))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i (i h5 (i h5 h5))
  h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i (i h5 h5) (i (i (i h5 (i
  h5 h3)) h3) h3))) h3) h3)) h3) h3) h3) h3) h3))) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3)))))

theorem part630 : tree Four.pass direction 21 (R (L (L (L (R (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan630
  decide +kernel

private def plan631 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i
  (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) (i (i (i h5 h3) h3)
  h3)) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3)
  h3) h3)) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) (i (i
  (i h5 h3) h3) h3)) h3)) h3) h3) h3) h3) h3)) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part631 : tree Four.pass direction 22 (R (L (L (R (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan631
  decide +kernel

private def plan632 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part632 : tree Four.pass direction 23 (R (L (R (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan632
  decide +kernel

end D4
end Segments.Subdivision
