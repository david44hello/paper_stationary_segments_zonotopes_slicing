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

private def plan436 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part436 : tree Four.pass direction 22 (L (R (L (R (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan436
  decide +kernel

private def plan437 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part437 : tree Four.pass direction 22 (R (R (L (R (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan437
  decide +kernel

private def plan438 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part438 : tree Four.pass direction 22 (L (L (R (R (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan438
  decide +kernel

private def plan439 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part439 : tree Four.pass direction 22 (R (L (R (R (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan439
  decide +kernel

private def plan440 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))))))

theorem part440 : tree Four.pass direction 22 (L (R (R (R (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan440
  decide +kernel

private def plan441 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  h5 h5) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5
  h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3)
  h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))))))

theorem part441 : tree Four.pass direction 22 (R (R (R (R (R (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan441
  decide +kernel

private def plan442 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3)
  h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4))))) (o (o (o (s 3 (i (i (i h5 h3) h3)
  h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))) (o
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3
  (i (i (i h5 h3) h3) h3)))))) (o (o (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))
  (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s
  3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o
  (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i
  (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i
  (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))))))

theorem part442 : tree Four.pass direction 25 (L (L (L (L (L (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan442
  decide +kernel

private def plan443 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3)
  h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o (s 3 (i (i (i h5 h3) h3)
  h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3
  (i (i (i h5 h3) h3) h3)))))) (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s
  3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o
  (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i
  (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i
  (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))))))

theorem part443 : tree Four.pass direction 25 (R (L (L (L (L (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan443
  decide +kernel

private def plan444 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3)
  h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o (s 3 (i (i (i h5 h3) h3)
  h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3
  (i (i (i h5 h3) h3) h3)))))) (o (o (o (s 3 (i (i (i h5 (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3)) (o (s 3
  (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (s 3 (i (i (i (i h5 h5) (i (i (i h5 h3) h3)
  h3)) h3) h3)) (s 3 (i (i (i (i h5 h5) (i (i (i (i h5 (i h5 h5)) h3) h3) h3)) h3) h3)))) (o (o (o (s 3
  (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i
  h5 h3) h3) h3)))) (o (o w3 w3) (o (s 3 (i (i (i h5 h3) h3) h3)) w3)))))

theorem part444 : tree Four.pass direction 25 (L (R (L (L (L (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan444
  decide +kernel

private def plan445 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3)
  h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o (s 3 (i (i (i h5 h3) h3)
  h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3
  (i (i (i h5 h3) h3) h3)))))) (o (o (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3))
  w3) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o (s 3 (i (i (i h5 h3) h3)
  h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o
  (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3
  (i (i (i h5 h3) h3) h3)))))))

theorem part445 : tree Four.pass direction 25 (R (R (L (L (L (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan445
  decide +kernel

end D4
end Segments.Subdivision
