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

private def plan268 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  (i h5 h5) h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5
  (i (i h5 h5) h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h2)))) (o (o (s 2 (i (i (i
  (i h5 (i (i h5 h5) h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h2))) (o (s 2 (i (i
  (i (i h5 (i (i h5 h3) h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h2))))))

theorem part268 : tree Four.pass direction 24 (L (L (L (L (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan268
  decide +kernel

private def plan269 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o
  (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4))))
  (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o (s 2
  (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4))))) (o
  (o (o (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3)
  h4))) (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3)
  h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h3)
  h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5
  h3) h3)) h3) h3) h4))))))

theorem part269 : tree Four.pass direction 24 (R (L (L (L (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan269
  decide +kernel

private def plan270 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h2))) (o
  (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5
  (i (i h5 h3) h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5
  h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))))

theorem part270 : tree Four.pass direction 24 (L (R (L (L (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan270
  decide +kernel

private def plan271 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h3) h3))
  h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h3)
  h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i
  h5 h3) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i
  (i h5 h3) h3)) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5)
  h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3)
  h4)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h5) h3)
  h3)) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3)
  h3) h4))))))

theorem part271 : tree Four.pass direction 24 (R (R (L (L (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan271
  decide +kernel

private def plan272 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3)
  h4))) (o (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3)
  h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h5)
  h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5
  (i h5 h5)) h3)) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i
  (i (i h5 (i (i h5 h3) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i
  (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4))
  (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3)
  h4)) (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4))))))

theorem part272 : tree Four.pass direction 24 (L (L (R (L (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan272
  decide +kernel

private def plan273 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 h5))
  h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i
  (i h5 (i h5 h3)) h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h4)) (s
  2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3))
  h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5
  (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i
  h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)))) (o (o (s 2 (i (i
  (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3)
  h4))) (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i (i h5 h5) h3)
  h3)) h3) h3) h4))))))

theorem part273 : tree Four.pass direction 24 (R (L (R (L (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan273
  decide +kernel

private def plan274 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h3) h3))
  h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i (i h5
  h3) h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i
  (i h5 h3) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h5) h3) h3)) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5 h5) (i
  (i (i h5 h3) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3)
  h3)) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 h5)) (i
  (i (i (i h5 h5) h3) h3) h3)) h3) h3) h4))))))

theorem part274 : tree Four.pass direction 24 (L (R (R (L (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan274
  decide +kernel

private def plan275 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h5)
  h3) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h4)) (s 2 (i (i
  (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i
  h5 h5)) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h4)))
  (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i (i (i
  h5 (i (i h5 h3) h3)) h3) h3)) h3) h3) h4)))))

theorem part275 : tree Four.pass direction 23 (L (R (R (R (L (R (L (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan275
  decide +kernel

private def plan276 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i
  (i (i h5 h3) h3) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3)
  h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3) h4)))) (o
  (o (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h5) h3) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i
  h5 (i h5 h5)) (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 (i h5 (i
  h5 h5))) (i (i (i (i (i h5 h5) h3) h3) h3) h3)) h3) h3) h3)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 h5)))
  (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3) h3)) h3) h3) h3)))))

theorem part276 : tree Four.pass direction 23 (R (R (R (R (L (R (L (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan276
  decide +kernel

private def plan277 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))) (o (s 2
  (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)))) (o (o (s 2 (i (i
  (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5
  h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5 h5)
  h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3)
  h2)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h4))))))

theorem part277 : tree Four.pass direction 24 (L (L (L (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan277
  decide +kernel

private def plan278 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h4)))) (o (o
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i
  (i (i (i h5 (i h5 h5)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h4))))) (o (o (o
  (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3)
  h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5
  (i h5 h3))) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h4)) (s 2 (i (i
  (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h4))))))

theorem part278 : tree Four.pass direction 24 (R (L (L (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan278
  decide +kernel

end D4
end Segments.Subdivision
