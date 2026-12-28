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

private def plan279 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3)
  h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5
  (i h5 h3)) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h2)) (s 2 (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h2)) (s 2 (i
  (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4))
  (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4))))))

theorem part279 : tree Four.pass direction 24 (L (R (L (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan279
  decide +kernel

private def plan280 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5
  (i h5 h3)) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4)) (s 2 (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h4))
  (s 2 (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 (i (i h5 h5)
  h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h4))) (o (s 2 (i (i
  (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)
  h4))))))

theorem part280 : tree Four.pass direction 24 (R (R (L (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan280
  decide +kernel

private def plan281 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3)
  h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5
  h5))) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i
  h5 (i h5 h5)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h4)) (s 2 (i (i
  (i (i (i h5 (i h5 (i h5 (i h5 h5)))) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5 (i h5 (i h5
  h3))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h4))) (o (s 2 (i (i (i (i
  (i h5 (i h5 (i h5 h3))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h4)))) (o
  (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i (i
  h5 h5) h3)))) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h3) h4)) (s
  2 (i (i (i (i (i h5 (i h5 (i (i h5 (i h5 h3)) h3))) h3) h3) h3) h3))))))

theorem part281 : tree Four.pass direction 24 (L (L (R (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan281
  decide +kernel

private def plan282 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5
  (i h5 h5)))) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i h5 h3)))) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 (i h5 (i h5 (i h5 (i (i h5 h3) h3))))) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i
  h5 (i h5 (i h5 (i h5 (i h5 h5))))) h3) h3) h3) h3)) (o (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5
  h3) h3) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i
  (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i h5
  (i h5 h5))))) h3) h3) h3) h4))))))

theorem part282 : tree Four.pass direction 23 (L (R (L (R (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan282
  decide +kernel

private def plan283 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i (i h5 h3) h3)))) h3) h3) h3) h3)) (o (s 2 (i (i (i (i (i
  h5 (i h5 (i h5 (i h5 h5)))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i h5 h3)))) h3) h3)
  h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5
  (i h5 h3))) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h4)) (s 2 (i (i
  (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i h5
  h3)))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i h5 h3)))) h3) h3) h3) h4))) (o (s 2 (i (i
  (i (i (i h5 (i h5 (i h5 (i h5 h3)))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i (i h5 h3)
  h3)))) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i (i h5 h3) h3)))) h3) h3) h3) h4))
  (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 (i (i
  h5 h5) (i (i (i h5 h3) h3) h3)))) h3) h3) h3) h3)) (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 (i h5 (i h5 (i
  h5 h3)))) h3))) h3) h3) h3) h3))))))

theorem part283 : tree Four.pass direction 23 (R (R (L (R (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan283
  decide +kernel

private def plan284 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5
  (i (i h5 h3) h3))) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 (i (i h5 h5)
  (i (i h5 h3) h3))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 (i h5 (i h5 h3)))
  h3) h3))) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) h3)) h3) h3) h3) h3))
  (o (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h4))))))

theorem part284 : tree Four.pass direction 23 (L (L (R (R (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan284
  decide +kernel

private def plan285 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i
  h5 (i h5 (i (i h5 h3) h3))) h3)) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3))
  h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i h5 (i (i (i h5 h5) h3) h3)) h3)) h3) h3) h3) h3))))
  (o (o (o (s 2 (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i h5 h5)
  h3)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i
  h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3))
  h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i
  (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3))
  h3) h3) h3) h4))))))

theorem part285 : tree Four.pass direction 23 (R (L (R (R (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan285
  decide +kernel

private def plan286 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i (i
  h5 h3) h3))) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 (i h5 (i (i
  h5 h3) h3))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3)
  h4))) (o (s 2 (i (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h5) h3) h3))) h3) h3) h3) h4)) (s 2 (i (i (i
  (i (i h5 (i (i h5 (i h5 h5)) (i (i (i (i h5 h5) h3) h3) h3))) h3) h3) h3) h4)))))

theorem part286 : tree Four.pass direction 22 (L (L (R (R (R (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan286
  decide +kernel

private def plan287 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 (i h5 h3)) h3))) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5
  (i (i h5 h5) (i (i (i h5 h5) (i (i (i h5 h5) h3) h3)) h3))) h3) h3) h3) h3))) (o (o (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3)
  h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))) (o (o (s 2 (i (i (i (i (i h5 (i (i h5 h5)
  (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3))) h3) h3) h3) h3)) (o (s 2 (i (i (i (i (i h5 h3)
  h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s
  2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part287 : tree Four.pass direction 22 (R (L (R (R (R (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan287
  decide +kernel

private def plan288 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i
  h5 (i h5 (i h5 h3))) h3)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i h5 (i h5
  h5))))) h3)) h3) h3) h3) h3)) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3)
  h3) h3) h3) h4))))) (o (o (s 2 (i (i (i (i (i h5 (i (i h5 (i (i h5 h5) (i (i h5 h3) h3))) h3)) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i h5 (i (i h5 (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3)) h3)) h3) h3) h3)
  h3))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part288 : tree Four.pass direction 22 (L (R (R (R (R (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan288
  decide +kernel

private def plan289 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part289 : tree Four.pass direction 22 (R (R (R (R (R (R (R (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan289
  decide +kernel

end D4
end Segments.Subdivision
