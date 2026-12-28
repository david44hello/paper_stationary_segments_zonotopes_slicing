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

private def plan491 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o
  (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)
  h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part491 : tree Four.pass direction 24 (L (R (L (L (R (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan491
  decide +kernel

private def plan492 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) w3) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3)
  h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3)
  h3) h3))))))

theorem part492 : tree Four.pass direction 24 (R (R (L (L (R (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan492
  decide +kernel

private def plan493 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o (s 3 (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part493 : tree Four.pass direction 26 (R (L (R (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan493
  decide +kernel

private def plan494 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i (i h5
  h3) h3)) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i (i (i h5 (i h5 (i h5 h3))) h3) h3)) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i
  h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3))))) (o (o
  (o (o (s 3 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i (i (i h5 (i
  h5 h5)) h3) h3)) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3))
  (s 3 (i (i (i (i (i h5 (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3)))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3)))) (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) (i
  (i (i (i h5 h3) h3) h3) h3)) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s
  3 (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3)))) (o (o (o w3 w3) (o w3 w3)) (o (s 3 (i
  (i (i (i (i (i h5 (i h5 (i h5 (i (i h5 (i h5 h5)) h3)))) h3) h3) h3) h3) h3)) (o w3 w3))))))

theorem part494 : tree Four.pass direction 24 (L (L (L (R (R (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan494
  decide +kernel

private def plan495 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))))

theorem part495 : tree Four.pass direction 23 (L (R (L (L (R (R (R (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan495
  decide +kernel

private def plan496 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5
  (i h5 h3))) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 (i (i h5 h3)
  h3))) h3) h3) h3) h3) h3)) (o w3 w3)) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3)
  h3)) (o w3 w3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) h3) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3))) (o (o (s 3 (i (i
  (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (o w3 w3)) (o (s 3 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 (i h5 h3))))) h3) h3) h3) h3) h3)
  h3))))))

theorem part496 : tree Four.pass direction 23 (R (R (L (L (R (R (R (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan496
  decide +kernel

private def plan497 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part497 : tree Four.pass direction 25 (R (L (R (R (R (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan497
  decide +kernel

private def plan498 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) w3) (o (s 3 (i (i (i (i (i (i (i h5
  h5) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)))) (o (o w3 w3)
  (o w3 w3))) (o (o (o (s 3 (i (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i
  (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)
  h3))))) (o (o (s 3 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)) w3) (o (o (s 3 (i (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)
  h3))) w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3)))))

theorem part498 : tree Four.pass direction 25 (L (R (R (R (R (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan498
  decide +kernel

private def plan499 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o w3 (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o
  w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (o w3 (o w3
  w3)) w3) (o (o (o w3 w3) (o w3 w3)) w3)) (o (o w3 w3) (o w3 w3)))))

theorem part499 : tree Four.pass direction 25 (R (R (R (R (R (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan499
  decide +kernel

private def plan500 : Four.Guide :=
  (o (o (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) w3) (o (s 3 (i (i (i (i h5 (i h5 (i h5 (i h5 h3)))) h3)
  h3) h3)) w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (o (o w3 w3) (o w3 w3)) (s 3 (i (i (i (i h5 (i h5 h3))
  h3) h3) h3))) (o (o (o w3 w3) (o w3 w3)) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (o w3
  w3)))) (o (o w3 w3) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o
  w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o (o (o w3 w3) (o
  w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (s 3 (i
  (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)) (o w3 w3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (o (o w3 w3) (o w3 w3)) (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (o w3 w3))))) (o (o (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (o (s 3 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3)) (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o w3 (o w3 w3)))) (o (o w3 w3) (o
  w3 w3))))))

theorem part500 : tree Four.pass direction 30 (L (L (R (L (R (L (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan500
  decide +kernel

private def plan501 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o w3
  w3) (o w3 w3))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3)))) (o (o (o w3 (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o w3 (o w3 w3))))))

theorem part501 : tree Four.pass direction 30 (R (L (R (L (R (L (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan501
  decide +kernel

end D4
end Segments.Subdivision
