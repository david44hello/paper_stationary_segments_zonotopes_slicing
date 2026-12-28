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

private def plan446 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3)
  h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o (s 3 (i (i (i h5 h3) h3)
  h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h3))
  (s 3 (i (i (i (i h5 h5) h3) h3) h3)))))) (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3)
  h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3)
  h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3)
  h3))))) (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i (i h5
  h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3
  (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3)
  h3) h3)))))))

theorem part446 : tree Four.pass direction 25 (L (L (R (L (L (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan446
  decide +kernel

private def plan447 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h5) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5
  (i h5 h5)) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  h5 h5)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3)
  h3))) (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))))))

theorem part447 : tree Four.pass direction 24 (L (R (L (R (L (L (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan447
  decide +kernel

private def plan448 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 (i h5 h5)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5
  h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3))
  (s 3 (i (i (i (i h5 h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i
  (i (i h5 (i h5 h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3)
  h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part448 : tree Four.pass direction 24 (R (R (L (R (L (L (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan448
  decide +kernel

private def plan449 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3)
  h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))))) (o (o (o (s 3 (i (i (i
  (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s
  3 (i (i (i (i h5 h5) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5)
  h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part449 : tree Four.pass direction 24 (L (L (R (R (L (L (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan449
  decide +kernel

private def plan450 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5
  h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3
  (i (i (i (i h5 h5) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h5) h3)
  h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3
  (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3)
  h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i
  (i (i h5 h3) h3) h3) h3))))))

theorem part450 : tree Four.pass direction 24 (R (L (R (R (L (L (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan450
  decide +kernel

private def plan451 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part451 : tree Four.pass direction 24 (L (R (R (R (L (L (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan451
  decide +kernel

private def plan452 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part452 : tree Four.pass direction 24 (R (R (R (R (L (L (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan452
  decide +kernel

private def plan453 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3))) (s 3
  (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3))) (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3))
  (o w3 w3)) (o (s 3 (i (i (i (i h5 (i h5 (i h5 (i h5 h3)))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5
  (i (i h5 h3) h3)))) h3) h3) h3))))) (o (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i
  h5 (i h5 h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i (i (i h5 (i (i h5 h3) h3)) h3) h3))) h3)
  h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o
  w3 w3) (o w3 w3))) (o (o (o w3 w3) (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) w3)) (o (o w3 w3) (o w3
  w3)))) (o (o (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)) (o w3 w3)) (o (s 3 (i (i (i
  (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)))) (o (o (o w3 w3) (o w3 w3))
  (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i h5 h5)))) h3)) h3) h3) h3)) (o w3 w3))))))

theorem part453 : tree Four.pass direction 26 (L (L (R (L (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan453
  decide +kernel

private def plan454 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5
  h3) h3) h3) h3)) w3) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))))) (o
  (o (o (s 3 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (o (s
  3 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3)
  h3) h3))) (s 3 (i (i (i (i (i h5 h5) (i (i (i (i h5 (i (i (i h5 h3) h3) h3)) h3) h3) h3)) h3) h3)
  h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i
  (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3))))))

theorem part454 : tree Four.pass direction 26 (R (L (R (L (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan454
  decide +kernel

private def plan455 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i (i h5 h5) h3) h3) h3)) w3) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i
  (i (i (i h5 h3) h3) h3) h3)))) (o (o w3 w3) (o w3 w3))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3))
  (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3)
  h3) h3) h3)))) (o (o w3 w3) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) w3)))) (o (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part455 : tree Four.pass direction 25 (L (L (R (R (L (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan455
  decide +kernel

private def plan456 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i
  (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) w3) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))))) (o (o (o (s 3
  (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3)
  h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i
  (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o (s 3 (i (i (i (i h5
  h3) h3) h3) h3)) w3)) (o (o w3 w3) (o w3 w3)))))

theorem part456 : tree Four.pass direction 25 (R (L (R (R (L (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan456
  decide +kernel

private def plan457 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (s 3 (i (i (i (i h5 (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h3))
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (s 3 (i (i (i (i h5 h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3))) (s 3 (i (i (i (i (i h5 (i (i h5 (i h5 (i
  h5 h3))) h3)) h3) h3) h3) h3))) (o (o (o w3 w3) (o w3 w3)) (o (s 3 (i (i (i (i (i h5 (i h5 (i (i h5 h5)
  h3))) h3) h3) h3) h3)) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part457 : tree Four.pass direction 26 (R (R (R (L (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan457
  decide +kernel

end D4
end Segments.Subdivision
