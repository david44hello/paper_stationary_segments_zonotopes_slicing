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

private def plan480 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i h5 (i h5 (i h5 (i h5 (i h5 (i h5 h3)))))) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i h5 (i h5 (i h5 (i (i h5 (i h5 h5)) h3)))) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i h5 (i h5
  h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) h3) h3) h3) h3))) (o (s 3 (i (i
  (i (i (i h5 (i h5 (i h5 (i h5 h5)))) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 (i h5 (i h5 h3))))
  h3) h3) h3) h3))))) (o (o (s 3 (i (i (i (i (i h5 (i h5 (i h5 (i (i (i h5 h3) h3) h3)))) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 (i h5 (i (i h5 (i h5 h3)) h3))) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i
  h5 (i h5 (i h5 (i h5 h3)))) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 (i h5 (i (i h5 h3) h3)))) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5
  (i (i h5 h5) h3))) h3) h3) h3) h3))))))

theorem part480 : tree Four.pass direction 23 (L (L (L (R (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan480
  decide +kernel

private def plan481 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  h5 h5) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3)
  h3)))) (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))))))

theorem part481 : tree Four.pass direction 22 (L (R (L (L (R (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan481
  decide +kernel

private def plan482 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))) (o (s 3 (i (i (i (i (i h5
  (i h5 (i (i h5 (i (i h5 h5) h3)) h3))) h3) h3) h3) h3)) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))
  (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s
  3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3)
  h3) h3) h3))))))

theorem part482 : tree Four.pass direction 22 (R (R (L (L (R (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan482
  decide +kernel

private def plan483 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3))
  (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3))))) (o (o (s 3 (i (i (i (i (i h5 (i (i h5 h5) h3))
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3))) (o (o (s 3 (i (i (i
  (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3))) (s 3 (i (i (i
  (i (i h5 (i (i h5 (i (i (i h5 (i h5 h3)) h3) h3)) h3)) h3) h3) h3) h3)))))

theorem part483 : tree Four.pass direction 23 (L (R (L (R (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan483
  decide +kernel

private def plan484 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 (i h5 (i (i (i h5 (i h5 h5)) h3) h3))) h3) h3) h3) h3)) (o w3 w3))
  (o (s 3 (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3)) (o w3 w3))) (o (o (o w3 w3) (o (s 3 (i (i
  (i (i (i h5 h3) h3) h3) h3) h3)) w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (s 3 (i (i (i (i (i h5 (i (i
  h5 (i h5 (i h5 h3))) h3)) h3) h3) h3) h3)) (o w3 w3)) (o (s 3 (i (i (i (i (i h5 (i (i h5 (i h5 h3))
  h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3)) h3) h3) h3)
  h3)))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part484 : tree Four.pass direction 23 (R (R (L (R (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan484
  decide +kernel

private def plan485 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part485 : tree Four.pass direction 22 (L (L (L (R (R (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan485
  decide +kernel

private def plan486 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part486 : tree Four.pass direction 22 (R (L (L (R (R (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan486
  decide +kernel

private def plan487 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part487 : tree Four.pass direction 22 (L (R (L (R (R (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan487
  decide +kernel

private def plan488 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part488 : tree Four.pass direction 22 (R (R (L (R (R (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan488
  decide +kernel

private def plan489 : Four.Guide :=
  (o (o (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) w3) (o (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)))) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s
  3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o w3 w3) (o w3 w3))) (o (o (o (s 3 (i (i (i (i (i h5 h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o w3 w3) (o (s 3 (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3)) w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))))))

theorem part489 : tree Four.pass direction 24 (R (R (R (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan489
  decide +kernel

private def plan490 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i
  (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))) (o (o (s 3
  (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5
  h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))))) (o (o (o (o (s 3 (i (i (i (i h5
  h3) h3) h3) h3)) w3) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o
  (o w3 w3) (o w3 w3))) (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5)
  h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)))) (o (o w3 w3) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) w3)))))

theorem part490 : tree Four.pass direction 25 (L (L (L (R (R (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan490
  decide +kernel

end D4
end Segments.Subdivision
