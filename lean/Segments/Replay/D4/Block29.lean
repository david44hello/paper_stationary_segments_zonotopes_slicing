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

private def plan310 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 2 (i (i (i
  (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 (i (i h5 h5) h3))
  h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i
  (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i (i h5 h3) h3))
  h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3)
  h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3) h3) h3))) (o (o
  w3 w3) (o w3 w3))) (o (o (s 2 (i (i (i (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h3) h3) h3))
  (s 2 (i (i (i (i (i (i h5 (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3)) h3) h3) h3) h3) h3))) (o (o w3
  w3) (o w3 w3)))))

theorem part310 : tree Four.pass direction 23 (R (L (R (R (L (R (R (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan310
  decide +kernel

private def plan311 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))))))

theorem part311 : tree Four.pass direction 24 (R (R (R (L (R (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan311
  decide +kernel

private def plan312 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h4))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2 (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))
  (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3)
  h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))))))

theorem part312 : tree Four.pass direction 24 (L (L (L (R (R (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan312
  decide +kernel

private def plan313 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h5)
  h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i
  (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i h5 (i h5 h5))
  h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3))))) (o
  (o (o (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i
  (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3)
  h3)) h3) h3) h3) h3) h3) h3))))))

theorem part313 : tree Four.pass direction 24 (R (L (L (R (R (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan313
  decide +kernel

private def plan314 : Four.Guide :=
  (o (o (o (o (o w3 w3) (o w3 w3)) (o (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2
  (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3)))) (o (o (o (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i
  (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i
  (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3)
  h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i
  (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3) h3) h3))))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 (s 2 (i (i (i (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3) h3) h3) h3)))
  (o w3 w3)))))

theorem part314 : tree Four.pass direction 25 (R (L (R (R (R (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan314
  decide +kernel

private def plan315 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3) h3)) (s
  2 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i
  (i (i h5 h5) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3))) (o (s
  2 (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 (i h5 (i h5
  (i h5 h3)))) h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i (i h5
  (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3))) h3) h3)) h3) h3) h3) h3) h3)) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part315 : tree Four.pass direction 23 (L (L (L (R (R (R (R (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan315
  decide +kernel

private def plan316 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i
  h5 (i h5 h3)) h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)
  h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3)
  h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3) h3)) (s
  2 (i (i (i (i (i (i (i h5 (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3) h3))))) (o (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part316 : tree Four.pass direction 23 (R (L (L (R (R (R (R (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan316
  decide +kernel

private def plan317 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))))))

theorem part317 : tree Four.pass direction 24 (R (L (R (R (R (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan317
  decide +kernel

private def plan318 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i (i
  h5 h5) h3) h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3) h3) h3) h3) h3)))) (o (o
  (s 2 (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3))
  h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 (i h5 h5))))) h3) h3)
  h3) h3) h3) h3) h3) h3))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o
  w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (s 2 (i (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3) h3))) (o (o w3 w3)
  (o w3 w3))) (o w3 (o (o w3 w3) w3))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3
  w3) w3) (o (o w3 w3) (o w3 w3))))))

theorem part318 : tree Four.pass direction 24 (L (R (R (R (R (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan318
  decide +kernel

private def plan319 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))))))

theorem part319 : tree Four.pass direction 24 (R (R (R (R (R (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan319
  decide +kernel

private def plan320 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2))) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o (s 2 (i (i (i (i (i (i (i h5 h5)
  h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h2))) (o w3 (s 2 (i (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3) h2)) (s 2 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h2))))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part320 : tree Four.pass direction 28 (L (L (L (R (R (R (L (L (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan320
  decide +kernel

end D4
end Segments.Subdivision
