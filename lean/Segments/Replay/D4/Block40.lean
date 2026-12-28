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

private def plan423 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part423 : tree Four.pass direction 22 (R (R (L (R (L (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan423
  decide +kernel

private def plan424 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i (i h5 h3) h3)))) h3)) h3) h3) h3)) (o (s 3 (i (i
  (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5
  (i (i h5 (i h5 h5)) h3))) h3)) h3) h3) h3)) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part424 : tree Four.pass direction 22 (L (L (R (R (L (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan424
  decide +kernel

private def plan425 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part425 : tree Four.pass direction 22 (R (L (R (R (L (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan425
  decide +kernel

private def plan426 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part426 : tree Four.pass direction 22 (L (R (R (R (L (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan426
  decide +kernel

private def plan427 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part427 : tree Four.pass direction 22 (R (R (R (R (L (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan427
  decide +kernel

private def plan428 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5
  (i h5 (i h5 h5)))) h3)) h3) h3) h3))) (o (o (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3 (i
  (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3
  (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3))))) (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5
  (i h5 h3)))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3))) (o (o
  (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5
  h5))) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3)) (s 3 (i (i (i (i
  h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3))))))

theorem part428 : tree Four.pass direction 23 (L (L (L (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan428
  decide +kernel

private def plan429 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5
  (i h5 (i h5 h3))) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i
  h5 (i h5 (i (i h5 (i h5 h3)) h3))) h3)) h3) h3) h3)) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i
  (i (i h5 h3) h3) h3) h3)))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i (i (i h5 h5) h3) h3))) h3)) h3)
  h3) h3)) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part429 : tree Four.pass direction 22 (L (R (L (L (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan429
  decide +kernel

private def plan430 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5
  (i h5 (i (i h5 h3) h3))) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i
  h5 (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h5 h3) h3) h3) h3) h3))) h3)) h3) h3) h3)) (o (s 3 (i (i
  (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))))

theorem part430 : tree Four.pass direction 22 (R (R (L (L (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan430
  decide +kernel

private def plan431 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i (i h5 h3) h3))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h3))) (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5
  h3)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3))))) (o (o (s 3 (i (i (i
  (i h5 (i (i h5 (i (i h5 (i h5 h3)) h3)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i (i h5 h3)
  h3)) h3)) h3) h3) h3))) (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3)) (s 3 (i (i (i
  (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3)
  h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3))))))

theorem part431 : tree Four.pass direction 23 (L (R (L (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan431
  decide +kernel

private def plan432 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i (i
  h5 (i h5 h3)) h3)) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i (i h5 (i h5 h5)) h3)) h3)) h3)
  h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3)) h3) h3) h3)))) (o (o (o (s 3
  (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3)
  h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i
  (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3)
  h3))))))

theorem part432 : tree Four.pass direction 22 (L (R (R (L (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan432
  decide +kernel

private def plan433 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i (i
  h5 h5) (i (i (i h5 (i h5 h3)) h3) h3)) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i (i (i h5
  h3) h3) h3)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i (i h5 (i h5 h5)) (i (i (i (i h5 (i (i h5 (i (i
  h5 h3) h3)) h3)) h3) h3) h3)) h3)) h3) h3) h3)))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i
  (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i
  (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part433 : tree Four.pass direction 22 (R (R (R (L (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan433
  decide +kernel

private def plan434 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part434 : tree Four.pass direction 22 (L (L (L (R (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan434
  decide +kernel

private def plan435 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part435 : tree Four.pass direction 22 (R (L (L (R (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan435
  decide +kernel

end D4
end Segments.Subdivision
