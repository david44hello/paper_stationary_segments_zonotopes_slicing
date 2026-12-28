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

private def plan371 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i
  h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 (i h5 h4)) h4)
  h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i
  h5 h4)) h4) h4))))) (o (o (o (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h5)
  h4)) h4) h4))) (o (s 2 (i (i (i h5 (i (i h5 h5) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h5) h4)) h4)
  h4)))) (o (o (s 2 (i (i (i h5 (i (i h5 h5) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h5) h3)) h4) h4)))
  (o (s 2 (i (i (i h5 (i (i h5 h5) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h5) h3)) h3) h4))))))

theorem part371 : tree Four.pass direction 24 (L (L (L (R (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan371
  decide +kernel

private def plan372 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i
  h5 (i (i h5 h5) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h5) h3)) h4) h4)))) (o (o (s 2 (i (i (i h5 (i
  h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h3)) h4) h4))) (o (s 2 (i (i (i h5 (i (i h5 h5) h3)) h4) h4))
  (s 2 (i (i (i h5 (i (i h5 h5) h3)) h3) h4))))) (o (o (o (s 2 (i (i (i h5 (i (i h5 h5) h3)) h4) h4)) (s
  2 (i (i (i h5 (i (i h5 h5) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2 (i (i (i
  h5 (i (i h5 h3) h3)) h3) h4)))) (o (o (s 2 (i (i (i h5 (i (i h5 h5) h3)) h3) h4)) (s 2 (i (i (i h5 (i
  (i h5 h5) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3)
  h3)) h3) h4))))))

theorem part372 : tree Four.pass direction 24 (R (L (L (R (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan372
  decide +kernel

private def plan373 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o
  (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)))) (o (o (s 2 (i
  (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i
  (i h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))))) (o (o (o (s 2 (i (i (i h5 (i (i
  h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i (i h5 h3) h3))
  h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)))) (o (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3)
  h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2
  (i (i (i h5 (i (i h5 h3) h3)) h3) h4))))))

theorem part373 : tree Four.pass direction 24 (L (R (L (R (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan373
  decide +kernel

private def plan374 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o
  (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)))) (o (o (s 2 (i
  (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i
  (i h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))))) (o (o (o (s 2 (i (i (i h5 (i (i
  h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i (i h5 h3) h3))
  h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)))) (o (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3)
  h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2
  (i (i (i h5 h3) h3) h4))))))

theorem part374 : tree Four.pass direction 24 (R (R (L (R (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan374
  decide +kernel

private def plan375 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h5 h3)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h5) h3)) h3) h4))) (o (s 2
  (i (i (i h5 (i (i h5 h5) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h5) h3)) h3) h4)))) (o (o (s 2 (i (i
  (i h5 (i (i h5 h5) h3)) h3) h4)) (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i (i
  h5 h5) h3)) h3) h4)) (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h4))))) (o (o (o (s 2 (i (i (i h5 (i (i h5
  h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i (i h5 h3) h3))
  h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)))) (o (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3)
  h4)) (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 3
  (i (i (i h5 (i (i h5 h3) h3)) h3) h4))))))

theorem part375 : tree Four.pass direction 24 (L (L (R (R (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan375
  decide +kernel

private def plan376 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h4)) (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h4))) (o
  (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h4)) (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h4)))) (o (o (s 3 (i
  (i (i h5 (i (i h5 h5) h3)) h3) h4)) (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h4))) (o (s 3 (i (i (i h5 (i
  (i h5 h3) h3)) h3) h4)) (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))))) (o (o (o (s 3 (i (i (i h5 (i (i
  h5 h3) h3)) h3) h4)) (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 3 (i (i (i h5 (i (i h5 h3) h3))
  h3) h4)) (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)))) (o (o (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3)
  h4)) (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 3
  (i (i (i h5 (i (i h5 h3) h3)) h3) h4))))))

theorem part376 : tree Four.pass direction 24 (R (L (R (R (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan376
  decide +kernel

private def plan377 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o
  (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)))) (o (o (s 2 (i
  (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i
  (i h5 h3) h3)) h3) h4)) (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))))) (o (o (o (s 2 (i (i (i h5 (i (i
  h5 h3) h3)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 2 (i (i (i h5 h3) h3) h4)) (s 2
  (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 3 (i (i (i h5 h3) h3)
  h4))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4))))))

theorem part377 : tree Four.pass direction 24 (L (R (R (R (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan377
  decide +kernel

private def plan378 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o
  (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3)
  h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3)
  h4))))) (o (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i (i h5
  h5) h3) h3) h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i
  (i h5 h3) h3) h4))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4))))))

theorem part378 : tree Four.pass direction 24 (R (R (R (R (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan378
  decide +kernel

private def plan379 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 3 (i (i (i
  h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 3 (i (i (i h5 (i h5 h4)) h4)
  h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i
  h5 h4)) h4) h4))))) (o (o (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4)))
  (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 3 (i (i (i h5
  (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 3 (i (i (i h5 (i h5 h3)) h4) h4)) (s 3
  (i (i (i h5 (i h5 h3)) h3) h4))))))

theorem part379 : tree Four.pass direction 24 (L (L (L (L (R (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan379
  decide +kernel

private def plan380 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 3 (i (i (i
  h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4)))) (o (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i
  (i h5 h3) h4) h4))) (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4))))) (o (o (o (s 3 (i
  (i (i h5 (i h5 h3)) h4) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 (i h5 h3)) h3) h4)) (s
  3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3
  (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))))))

theorem part380 : tree Four.pass direction 24 (R (L (L (L (R (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan380
  decide +kernel

private def plan381 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 (i h5 h3)) h4) h4)) (s 3 (i (i (i h5 (i h5 h3)) h3) h4))) (o (s 3 (i (i
  (i h5 (i h5 h3)) h3) h4)) (s 3 (i (i (i h5 (i h5 h3)) h3) h4)))) (o (o (s 3 (i (i (i h5 (i h5 h3)) h3)
  h4)) (s 3 (i (i (i h5 (i h5 h3)) h3) h4))) (o (s 3 (i (i (i h5 (i h5 h3)) h3) h4)) (s 3 (i (i (i h5 (i
  h5 h3)) h3) h4))))) (o (o (o (s 3 (i (i (i h5 (i h5 h3)) h3) h4)) (s 3 (i (i (i h5 (i h5 h3)) h3) h4)))
  (o (s 3 (i (i (i h5 (i h5 h3)) h3) h4)) (s 3 (i (i (i h5 (i h5 h3)) h3) h4)))) (o (o (s 3 (i (i (i h5
  (i h5 h3)) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h4)) (s 3
  (i (i (i h5 h3) h3) h4)))))) (o (o (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s
  3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))))) (o (o (o
  (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i
  (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i
  (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))))))

theorem part381 : tree Four.pass direction 25 (R (L (L (R (L (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan381
  decide +kernel

end D4
end Segments.Subdivision
