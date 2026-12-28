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

private def plan360 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4))) (o (s 3 (i (i (i h5 h3) h4)
  h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h3) h4)))
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))))) (o (o (o (s 3 (i (i (i h5 h3) h3)
  h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3
  (i (i (i h5 h3) h3) h4)))))) (o (o (o (s 3 (i (i (i h5 (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3)
  h3))) h3) h3)) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (s 3 (i (i (i h5 (i
  (i h5 (i h5 (i h5 h5))) h3)) h3) h3)) (s 3 (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3)))) (o (o
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3
  (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3
  (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h3)))))))

theorem part360 : tree Four.pass direction 25 (R (L (R (L (R (R (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan360
  decide +kernel

private def plan361 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3)) (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3)
  h3))) (o (s 3 (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3) h3)) (s 3 (i (i (i h5 (i (i h5 h3) h3))
  h3) h3)))) (o (o (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i
  (i (i h5 (i (i h5 h3) h3)) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o (o (s 3 (i (i (i h5 (i (i
  h5 (i h5 h3)) h3)) h3) h3)) (s 3 (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3))) (s 3 (i (i (i h5 (i (i
  (i h5 (i h5 (i h5 h5))) h3) h3)) h3) h3))) (o (o (s 3 (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3)
  h3)) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (s 3 (i (i (i h5 (i (i h5 h3)
  h3)) h3) h3)) (s 3 (i (i (i h5 (i (i h5 (i (i (i h5 h3) h3) h3)) h3)) h3) h3))))) (o (o (s 3 (i (i (i
  h5 (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3)) (s 3 (i (i (i h5 (i (i (i h5 h3) h3) h3)) h3) h3))) (o (o
  (s 3 (i (i (i h5 (i (i h5 h3) h3)) h3) h3)) (s 3 (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3))) (s 3 (i
  (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3))))))

theorem part361 : tree Four.pass direction 26 (R (R (L (R (R (L (L (L (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan361
  decide +kernel

private def plan362 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3)
  h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o w3 w3) (o (s 3 (i (i (i h5 h3) h3) h3)) w3))) (o (o (o (s 3
  (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i
  h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i
  h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part362 : tree Four.pass direction 27 (L (R (R (R (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan362
  decide +kernel

private def plan363 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3)
  h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5
  h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i
  (i h5 (i h5 h3)) h3) h3) h3)))))) (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) w3) (o (s 3 (i (i (i (i h5
  h5) h3) h3) h3)) w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i
  (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)))) (o (o w3 w3) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) w3)))))

theorem part363 : tree Four.pass direction 27 (R (R (R (R (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan363
  decide +kernel

private def plan364 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4)
  h4)) (s 2 (i (i (i h5 h4) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))))) (o (o (o (s 2 (i (i (i h5 h4) h4)
  h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))) (o
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2
  (i (i (i h5 h4) h4) h4)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s
  2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))))) (o (o (o
  (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i
  (i (i h5 (i h4 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4)
  h4))) (o (s 2 (i (i (i h5 (i h4 h4)) h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4)))))))

theorem part364 : tree Four.pass direction 25 (L (L (L (L (L (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan364
  decide +kernel

private def plan365 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4)
  h4)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 (i h4
  h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h4 h4)) h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4))))) (o (o (o
  (s 2 (i (i (i h5 (i h4 h4)) h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h5
  h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i
  (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4)
  h4))))))

theorem part365 : tree Four.pass direction 24 (L (R (L (L (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan365
  decide +kernel

private def plan366 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h4 h4)) h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4))) (o (s 2 (i (i (i
  h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 (i h5 h4)) h4)
  h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i
  h5 h4)) h4) h4))))) (o (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4)))
  (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5
  (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2
  (i (i (i h5 (i h5 h4)) h4) h4))))))

theorem part366 : tree Four.pass direction 24 (R (R (L (L (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan366
  decide +kernel

private def plan367 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4)
  h4)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4)
  h4) h4))) (o (s 2 (i (i (i h5 (i h4 h4)) h4) h4)) (s 3 (i (i (i h5 (i h4 h4)) h4) h4))))) (o (o (o (s 2
  (i (i (i h5 (i h4 h4)) h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h5 h4))
  h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i
  (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4)
  h4))))))

theorem part367 : tree Four.pass direction 24 (L (L (R (L (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan367
  decide +kernel

private def plan368 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 (i h4 h4)) h4) h4))) (o (s 3 (i (i (i h5 (i
  h4 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 3 (i (i (i h5 (i h4 h4)) h4) h4)) (s 3
  (i (i (i h5 (i h4 h4)) h4) h4))) (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4))
  h4) h4))))) (o (o (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 3
  (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 3 (i (i (i h5 (i h5
  h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i
  (i h5 (i h5 h4)) h4) h4))))))

theorem part368 : tree Four.pass direction 24 (R (L (R (L (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan368
  decide +kernel

private def plan369 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i
  h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 (i h5 h4)) h4)
  h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i
  h5 h4)) h4) h4))))) (o (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4)))
  (o (s 2 (i (i (i h5 (i h5 h3)) h4) h4)) (s 2 (i (i (i h5 (i h5 h3)) h4) h4)))) (o (o (s 2 (i (i (i h5
  (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h3)) h4) h4))) (o (s 2 (i (i (i h5 (i h5 h3)) h4) h4)) (s 3
  (i (i (i h5 (i h5 h3)) h3) h4))))))

theorem part369 : tree Four.pass direction 24 (L (R (R (L (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan369
  decide +kernel

private def plan370 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 3 (i (i (i
  h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h3)) h4) h4)))) (o (o (s 3 (i (i (i h5 (i h5 h4)) h4)
  h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 3 (i (i (i h5 (i h5 h3)) h4) h4)) (s 3 (i (i (i h5 (i
  h5 h3)) h3) h4))))) (o (o (o (s 3 (i (i (i h5 (i h5 h3)) h4) h4)) (s 3 (i (i (i h5 (i h5 h3)) h3) h4)))
  (o (s 3 (i (i (i h5 (i h5 h3)) h3) h4)) (s 3 (i (i (i h5 (i h5 h3)) h3) h4)))) (o (o (s 3 (i (i (i h5
  (i h5 h3)) h3) h4)) (s 3 (i (i (i h5 (i h5 h3)) h3) h4))) (o (s 3 (i (i (i h5 (i h5 h3)) h3) h4)) (s 3
  (i (i (i h5 (i h5 h3)) h3) h4))))))

theorem part370 : tree Four.pass direction 24 (R (R (R (L (L (L (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan370
  decide +kernel

end D4
end Segments.Subdivision
