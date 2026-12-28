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

private def plan392 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4))) (o (s 2
  (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)))) (o (o (s 2 (i (i
  (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i
  h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i h5
  h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i
  h5 h5))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i
  h5 (i h5 h5))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4))) (o (s 2 (i (i (i (i h5
  (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4))))))

theorem part392 : tree Four.pass direction 24 (R (R (L (L (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan392
  decide +kernel

private def plan393 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h5) h3) h3)
  h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h4)) (s 3 (i (i (i (i h5
  h5) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))
  (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)))) (o (o (s 3 (i (i
  (i (i h5 h5) h3) h3) h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 3 (i (i (i (i h5 (i h5 h5)) h3)
  h3) h4)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h4))))))

theorem part393 : tree Four.pass direction 24 (L (L (R (L (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan393
  decide +kernel

private def plan394 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 3 (i (i (i
  (i h5 h5) h3) h3) h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h5) h3) h3)
  h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h4)) (s 3 (i (i (i (i h5
  h5) h3) h3) h4))))) (o (o (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 3 (i (i (i (i h5 (i h5 h5))
  h3) h3) h4))) (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3)
  h4)))) (o (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)))
  (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3))))))

theorem part394 : tree Four.pass direction 24 (R (L (R (L (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan394
  decide +kernel

private def plan395 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4))) (o
  (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4))))
  (o (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 3 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4)))
  (o (s 3 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4)) (s 3 (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) h3)
  h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5
  h3))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i
  h5 h3))) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 3 (i (i (i (i h5 (i
  h5 (i h5 h3))) h3) h3) h4))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 3 (i (i (i (i h5
  (i h5 (i h5 h3))) h3) h3) h4))))))

theorem part395 : tree Four.pass direction 24 (L (R (R (L (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan395
  decide +kernel

private def plan396 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4)) (s 3 (i (i (i (i h5 (i h5 (i h5 h5)))
  h3) h3) h4))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 3 (i (i (i (i h5 (i h5 (i h5
  h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5
  (i h5 h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  h5 (i h5 h3))) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i
  (i (i h5 (i h5 (i h5 h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i
  (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3))
  (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3))))))

theorem part396 : tree Four.pass direction 24 (R (R (R (L (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan396
  decide +kernel

private def plan397 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5)))
  h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5
  h3))) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5
  (i h5 h3))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i
  h5 (i h5 h3))) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i
  (i (i h5 (i h5 (i h5 h3))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i
  (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3)
  h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i (i h5 h3)
  h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h4))))))

theorem part397 : tree Four.pass direction 24 (L (L (L (R (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan397
  decide +kernel

private def plan398 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h3)))
  h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5
  h3))) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5
  (i h5 h3))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i
  h5 (i h5 h3))) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h4)) (s 2
  (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i (i h5 h3) h3)))
  h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i
  h5 (i (i h5 h3) h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h4))) (o (s 2
  (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3)
  h3) h4))))))

theorem part398 : tree Four.pass direction 24 (R (L (L (R (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan398
  decide +kernel

private def plan399 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i (i
  h5 h3) h3))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5
  h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h4)) (s 2 (i (i (i (i h5
  (i h5 (i (i h5 h3) h3))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i
  h5 (i (i h5 h5) h3)) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4)) (s 2
  (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3)
  h4)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i (i
  h5 h5) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i
  h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3)
  h3) h4))))))

theorem part399 : tree Four.pass direction 24 (L (R (L (R (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan399
  decide +kernel

private def plan400 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i (i
  h5 h3) h3))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i
  (i h5 h5) h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i h5 (i (i (i h5 h5) h3) h3))) h3) h3) h4)) (s
  2 (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3))) (o (s 2 (i (i (i (i h5 (i (i h5
  h5) h3)) h3) h3) h3)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3))))) (o (o (o (s 2 (i (i
  (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) h3)) h3)
  h3) h3))) (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i
  h5 (i h5 (i (i h5 h5) h3))) h3)) h3) h3) h3)))) (o (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i h5
  h3)))) h3)) h3) h3) h3)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i h5 h3)))) h3)) h3) h3) h3))) (o (s
  2 (i (i (i (i h5 (i (i h5 (i h5 (i (i h5 (i h5 h3)) h3))) h3)) h3) h3) h3)) (o (s 2 (i (i (i (i h5 (i
  (i h5 (i h5 h5)) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) h3)) h3) h3)
  h4)))))))

theorem part400 : tree Four.pass direction 24 (R (R (L (R (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan400
  decide +kernel

private def plan401 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h3)))
  h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i
  (i h5 h5) h3))) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 3 (i (i (i
  (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i h5 (i h5 (i
  (i h5 h3) h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3))) (o (s 2 (i (i
  (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)) (s 2 (i (i (i (i h5 (i h5 (i (i (i h5 h5) h3) h3))) h3)
  h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i
  (i h5 h3) h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3))))))

theorem part401 : tree Four.pass direction 24 (L (L (R (R (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan401
  decide +kernel

end D4
end Segments.Subdivision
