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

private def plan402 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i (i h5
  (i h5 h5)) h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)) (s 3 (i (i
  (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 (i h5 h3))
  h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i
  h5 (i (i h5 h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)))))

theorem part402 : tree Four.pass direction 23 (L (R (L (R (R (L (R (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan402
  decide +kernel

private def plan403 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i h5 (i (i (i h5 h5) h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5
  h5) (i (i (i h5 (i h5 h3)) h3) h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h5) (i (i (i (i h5
  h5) h3) h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3))) h3)
  h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3))) (o (s 3 (i (i (i (i
  h5 (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3)
  h3))) h3) h3) h3)) (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3))))))

theorem part403 : tree Four.pass direction 23 (R (R (L (R (R (L (R (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan403
  decide +kernel

private def plan404 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  (i h5 h5) (i (i (i (i h5 h5) h3) h3) h3))) h3) h3) h3))) (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 (i h5
  h5))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i h5 (i h5 h5))))) h3)) h3) h3)
  h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3))) h3) h3) h3)) (s 3
  (i (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h5 h3) h3) h3) h3) h3))) h3) h3) h3))) (o (o
  (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3)
  h3) h3))))))

theorem part404 : tree Four.pass direction 23 (L (L (R (R (R (L (R (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan404
  decide +kernel

private def plan405 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i (i h5 h3) h3)))) h3)) h3) h3) h3)) (o (s 2 (i (i
  (i (i h5 (i (i h5 h5) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3)))) (o
  (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i h5
  (i h5 h3))) h3)) h3) h3) h3))) (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3)) (s 2
  (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i h5 (i (i h5 (i
  h5 h5)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3))) (o (s 3 (i
  (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3)))
  h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3)) (s 3 (i (i
  (i (i h5 (i (i h5 (i h5 (i (i h5 h3) h3))) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i
  (i h5 h5) h3))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i (i h5 h3) h3))) h3)) h3) h3)
  h3))))))

theorem part405 : tree Four.pass direction 23 (R (L (R (R (R (L (R (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan405
  decide +kernel

private def plan406 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i h5 (i (i (i h5 h5) h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i
  h5 h5) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3)) (s
  3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5
  h5)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i h5 h5)))) h3)) h3) h3) h3))))) (o (o
  (o (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3)
  h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5))
  h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) h3)) h3) h3) h3)) (s 3 (i (i
  (i (i h5 (i (i h5 (i h5 (i h5 (i h5 h3)))) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i
  h5 (i h5 h5)))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i (i h5 h3) h3)))) h3)) h3)
  h3) h3))))))

theorem part406 : tree Four.pass direction 23 (L (R (R (R (R (L (R (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan406
  decide +kernel

private def plan407 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i h5 h3)))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3)
  h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i (i h5 (i h5 h3)) h3))) h3)) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i h5 (i (i h5 (i h5 (i (i h5 h3) h3))) h3)) h3) h3) h3)) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4))
  (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part407 : tree Four.pass direction 22 (L (R (R (R (R (R (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan407
  decide +kernel

private def plan408 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i (i h5 h5) h3))) h3)) h3) h3) h3)) (o (s 2 (i (i (i (i h5
  h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i (i h5
  (i h5 (i (i h5 h5) h3))) h3))) h3)) h3) h3) h3)) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i
  (i h5 h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3)
  h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i
  (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4))
  (s 3 (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part408 : tree Four.pass direction 22 (R (R (R (R (R (R (L (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan408
  decide +kernel

private def plan409 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 3 (i (i (i
  (i h5 h5) h3) h3) h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h5) h3) h3)
  h4)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3)) (s 3 (i (i (i
  (i h5 (i h5 h5)) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 3 (i (i (i (i
  h5 (i h5 h5)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3)) (s 3 (i (i (i (i h5
  (i h5 (i h5 h5))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3)) (s 3 (i (i (i (i h5
  (i h5 h5)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  h5 (i h5 h5))) h3) h3) h3))))))

theorem part409 : tree Four.pass direction 24 (L (L (L (L (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan409
  decide +kernel

private def plan410 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 (i h5 h5)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5
  h5) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3)
  h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 (i h5
  h5))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i
  h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3))))))

theorem part410 : tree Four.pass direction 24 (R (L (L (L (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan410
  decide +kernel

private def plan411 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h3)))
  h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5
  h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5
  (i h5 h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  h5 (i h5 h3))) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i
  (i (i h5 (i h5 (i h5 h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h3))
  (s 3 (i (i (i (i h5 (i h5 (i (i h5 (i h5 h5)) h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 (i
  h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5
  (i (i h5 h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3))))))

theorem part411 : tree Four.pass direction 24 (L (R (L (L (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan411
  decide +kernel

private def plan412 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h3)))
  h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5
  h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5
  (i h5 h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  h5 (i (i h5 h5) h3))) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i (i h5
  h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i
  (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i (i (i h5 h3)
  h3) h3))) h3) h3) h3))))))

theorem part412 : tree Four.pass direction 24 (R (R (L (L (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan412
  decide +kernel

end D4
end Segments.Subdivision
