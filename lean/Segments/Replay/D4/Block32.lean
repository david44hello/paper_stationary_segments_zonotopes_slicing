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

private def plan343 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4)
  h4)) (s 2 (i (i (i h5 h4) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))))) (o (o (o (s 2 (i (i (i h5 h4) h4)
  h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))) (o
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2
  (i (i (i h5 h4) h4) h4)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s
  2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))))) (o (o (o
  (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i
  (i (i h5 h4) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i
  (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))))))

theorem part343 : tree Four.pass direction 25 (R (L (R (L (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan343
  decide +kernel

private def plan344 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4))) (o (s 2 (i (i (i h4 h4) h4)
  h4)) (s 2 (i (i (i h4 h4) h4) h4)))) (o (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4)))
  (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4))))) (o (o (o (s 2 (i (i (i h4 h4) h4)
  h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))) (o
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2
  (i (i (i h5 h4) h4) h4)))))) (o (o (o (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3 (i (i (i h4 h4) h4) h4)))
  (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h4 h4) h4) h4)) (s
  3 (i (i (i h4 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))))) (o (o (o
  (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i
  (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i
  (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))))))

theorem part344 : tree Four.pass direction 25 (L (R (R (L (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan344
  decide +kernel

private def plan345 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4)
  h4)) (s 2 (i (i (i h5 h4) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))))) (o (o (o (s 2 (i (i (i h5 h4) h4)
  h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))) (o
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 3
  (i (i (i h5 h4) h4) h4)))))) (o (o (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))
  (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s
  3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))))) (o (o (o
  (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i
  (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i
  (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))))))

theorem part345 : tree Four.pass direction 25 (R (R (R (L (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan345
  decide +kernel

private def plan346 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4))) (o
  (s 3 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i h4 h4)) h4)))) (o (o
  (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i h4 h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 (i h5 h4)))) (i (i h4
  h4) h4)) h4))) (o (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i (i h4 h4) h4)) h4)) (s 3 (i (i (i h5 (i h5 (i
  h5 (i h5 h4)))) (i (i (i h4 h4) h4) h4)) h4))))) (o (o (o (s 3 (i (i (i h5 (i h5 h5)) (i h4 h4)) h4))
  (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i h4 h4)) h4))) (o (s 3 (i (i (i h5 (i h5 h5)) (i h4 h4)) h4)) (s 3
  (i (i (i h5 (i h5 (i h5 h5))) (i (i h4 h4) h4)) h4)))) (o (o (s 3 (i (i (i h5 (i h5 (i h5 (i h5 h4))))
  (i (i h4 h4) h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 (i h5 (i h5 (i h5 h4)))))) (i (i (i (i h4 h4) h4)
  h4) h4)) h4))) (o (s 3 (i (i (i h5 (i h5 (i h5 (i h5 h5)))) (i (i (i h4 h4) h4) h4)) h4)) (o (s 3 (i (i
  h4 h4) h4)) (s 3 (i (i h4 h4) h4)))))))

theorem part346 : tree Four.pass direction 25 (L (L (L (R (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan346
  decide +kernel

private def plan347 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i h5 (i h5 (i h5 (i h5 h4))))) (i (i (i h4 h4) h4) h4)) h4)) (o (s 3 (i
  (i h4 h4) h4)) (s 3 (i (i h4 h4) h4)))) (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i
  (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))))) (o (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s
  3 (i (i (i h4 h4) h4) h4)) (s 3 (i (i (i h4 h4) h4) h4)))) (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4
  h4) h4))) (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3 (i (i (i h4 h4) h4) h4)))))) (o (o (o (o (s 3 (i (i h4
  h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4)))) (o (o (s 3 (i (i h4
  h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))))) (o (o (o (s 3 (i
  (i (i h4 h4) h4) h4)) (s 3 (i (i (i h4 h4) h4) h4))) (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3 (i (i (i h4
  h4) h4) h4)))) (o (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3 (i (i (i h4 h4) h4) h4))) (o (s 3 (i (i (i h4
  h4) h4) h4)) (s 3 (i (i (i h4 h4) h4) h4)))))))

theorem part347 : tree Four.pass direction 25 (R (L (L (R (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan347
  decide +kernel

private def plan348 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i h5 h5)) (i h4 h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 h5))) (i (i h4 h4)
  h4)) h4))) (o (s 3 (i (i (i h5 (i h5 h5)) (i (i h4 h4) h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 h5))) (i
  (i (i h4 h4) h4) h4)) h4)))) (o (o (s 3 (i (i (i h5 (i h5 (i h5 (i h5 h5)))) (i (i (i (i (i (i (i h4
  h4) h4) h4) h4) h4) h4) h4)) h4)) (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4)))) (o (s 3 (i (i (i
  h5 (i h5 (i h5 (i h5 h5)))) (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h4) h4) h4)) h4)) (o
  (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4)))))) (o (o (o (s 3 (i (i (i h5 (i h5 h5)) h3) h4)) (s 3 (i
  (i (i h5 (i h5 (i h5 h5))) h3) h4))) (s 3 (i (i (i h5 (i h5 (i h5 (i h5 h3)))) h3) h3))) (o (o (s 3 (i
  (i (i h5 (i h5 (i h5 (i h5 h5)))) h3) h3)) (s 3 (i (i (i h5 (i h5 (i h5 (i h5 (i h5 h3))))) h3) h3)))
  (s 3 (i (i (i h5 (i h5 (i h5 (i (i h5 (i (i h5 h3) h3)) h3)))) h3) h3)))))

theorem part348 : tree Four.pass direction 25 (L (R (L (R (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan348
  decide +kernel

private def plan349 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4
  h4) h4)))) (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3
  (i (i (i h4 h4) h4) h4))))) (o (o (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3 (i (i (i h4 h4) h4) h4))) (o (s
  3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3 (i
  (i (i h4 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))))) (o (o (o (s 3
  (i (i (i h5 (i h5 (i h5 (i h5 (i h5 h3))))) h3) h3)) (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3 (i (i (i h4
  h4) h4) h4)))) (o (s 3 (i (i (i h5 (i h5 (i h5 (i h5 h3)))) h3) h3)) (s 3 (i (i (i h5 (i h5 (i h5 (i h5
  h3)))) h3) h3)))) (o (o (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i
  (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o (s 3 (i (i (i h5 (i h5 (i h5 (i (i h5 h3) h3))))
  h3) h3)) (s 3 (i (i (i h5 (i h5 (i h5 (i (i (i h5 (i h5 h5)) h3) h3)))) h3) h3))))))

theorem part349 : tree Four.pass direction 25 (R (R (L (R (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan349
  decide +kernel

private def plan350 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3 (i (i (i h4 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4)
  h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))
  (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))))) (o (o (o (s 3 (i (i (i h5 h4) h4)
  h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o
  (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3
  (i (i (i h5 h4) h4) h4)))))) (o (o (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))
  (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s
  3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))))) (o (o (o
  (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i
  (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i
  (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))))))

theorem part350 : tree Four.pass direction 25 (L (L (R (R (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan350
  decide +kernel

end D4
end Segments.Subdivision
