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

private def plan382 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4))) (o (s 3 (i (i (i h5 h3) h3)
  h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))))) (o (o (o (s 3 (i (i (i h5 h3) h3)
  h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3
  (i (i (i h5 h3) h3) h4)))))) (o (o (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s
  3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))))) (o (o (o
  (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i
  (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i
  (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))))))

theorem part382 : tree Four.pass direction 25 (L (R (L (R (L (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan382
  decide +kernel

private def plan383 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3)
  h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))))) (o (o (o (s 3 (i (i (i h5 h3) h3)
  h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3
  (i (i (i h5 h3) h3) h4)))))) (o (o (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s
  3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))))) (o (o (o
  (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i
  (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i
  (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))))))

theorem part383 : tree Four.pass direction 25 (R (R (L (R (L (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan383
  decide +kernel

private def plan384 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h4)) (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h4)))
  (o (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)))) (o (o (s 3
  (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i
  h5 h3) h3) h4))))) (o (o (o (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s
  3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))))) (o (o (o
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3
  (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3
  (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))))) (o (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3
  (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3
  (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i
  h5 h3) h3) h4)))))))

theorem part384 : tree Four.pass direction 25 (L (L (R (R (L (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan384
  decide +kernel

private def plan385 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3)
  h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))))) (o (o (o (s 3 (i (i (i h5 h3) h3)
  h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h4)) (s 3 (i (i (i (i h5
  h5) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4))) (o
  (s 3 (i (i (i (i h5 h5) h3) h3) h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4)))))) (o (o (o (o (s 3 (i (i (i
  h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3)
  h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3)
  h3) h4)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h4)) (s 3 (i (i (i
  (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))))
  (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5
  h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3)))))))

theorem part385 : tree Four.pass direction 25 (R (L (R (R (L (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan385
  decide +kernel

private def plan386 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3)
  h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o (s 3 (i (i (i h5 h3) h3)
  h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h3)))) (o
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3
  (i (i (i h5 h3) h3) h3)))))) (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s
  3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o
  (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i
  (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i
  (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))))))

theorem part386 : tree Four.pass direction 25 (L (R (R (R (L (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan386
  decide +kernel

private def plan387 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i (i h5 h5) h3)
  h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5
  h3) h3) h3))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))))) (o (o (o
  (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h5)
  h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i
  (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h5))
  h3) h3) h3))))))

theorem part387 : tree Four.pass direction 24 (L (R (R (R (R (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan387
  decide +kernel

private def plan388 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5
  h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3
  (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3)
  h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3
  (i (i (i (i h5 (i h5 h5)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3)))) (o (o (s 3 (i (i
  (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5
  h5)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3))))))

theorem part388 : tree Four.pass direction 24 (R (R (R (R (R (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan388
  decide +kernel

private def plan389 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 h3) h3) h4)) (s 2 (i (i (i h5 h3) h3) h4))) (o (s 2 (i (i (i (i h5 h5) h3)
  h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))) (o (o (s 2 (i (i (i h5 h3) h3) h4)) (s 2 (i (i (i h5
  h3) h3) h4))) (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))))) (o (o (o
  (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h5)
  h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i
  (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3)
  h4))))))

theorem part389 : tree Four.pass direction 24 (L (L (L (L (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan389
  decide +kernel

private def plan390 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 h3) h3) h4)) (s 2 (i (i (i h5 h3) h3) h4))) (o (s 2 (i (i (i (i h5 h5) h3)
  h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i
  (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3)
  h4))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i
  (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h5) h3)
  h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i
  h5 h5) h3) h3) h4))))))

theorem part390 : tree Four.pass direction 24 (R (L (L (L (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan390
  decide +kernel

private def plan391 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h5) h3)
  h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i
  (i (i (i h5 (i h5 h5)) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i
  (i (i h5 (i h5 h5)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i
  h5 h5)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5))
  h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5
  h5))) h3) h3) h4))))))

theorem part391 : tree Four.pass direction 24 (L (R (L (L (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan391
  decide +kernel

end D4
end Segments.Subdivision
