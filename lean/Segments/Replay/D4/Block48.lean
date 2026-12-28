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

private def plan513 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i
  (i (i h5 h3) h3) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h4))
  (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h5) (i
  (i (i (i h5 h5) h3) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3)
  h3)) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3) h4)))))

theorem part513 : tree Four.pass direction 22 (L (R (L (R (L (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan513
  decide +kernel

private def plan514 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5
  h5)) (i (i (i (i h5 (i h5 h5)) h3) h3) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i (i
  (i h5 (i h5 h5)) h3) h3) h3)) h3) h3) h3)) (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 (i h5 (i (i
  h5 h3) h3))) h3) h3) h3)) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 (i (i
  h5 h5) h3)) h3) h3) h3)) h3) h3) h3)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h5 (i h5
  (i h5 h5))) h3) h3) h3) h3)) h3) h3) h3))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i
  h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part514 : tree Four.pass direction 22 (R (R (L (R (L (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan514
  decide +kernel

private def plan515 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 (i h5 h5))) h3) h3)) h3) h3) h4)) (s 2 (i (i (i
  (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i
  h5 (i h5 h3))) h3) h3)) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i (i h5 h5) (i (i (i h5
  h3) h3) h3))) h3) h3)) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i (i h5 (i h5 h3))
  h3)) h3) h3)) h3) h3) h3)) (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h5) (i (i (i h5 (i (i h5
  h5) h3)) h3) h3)) h3) h3)) h3) h3) h3))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part515 : tree Four.pass direction 22 (L (L (R (R (L (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan515
  decide +kernel

private def plan516 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part516 : tree Four.pass direction 22 (R (L (R (R (L (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan516
  decide +kernel

private def plan517 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part517 : tree Four.pass direction 22 (L (R (R (R (L (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan517
  decide +kernel

private def plan518 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i (i
  (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))))

theorem part518 : tree Four.pass direction 22 (R (R (R (R (L (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan518
  decide +kernel

private def plan519 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3)) (s 2 (i (i (i (i h5 (i (i h5 (i h5
  h3)) h3)) h3) h3) h3))) (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3)) (s 2 (i (i (i (i
  h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h3)))) (o (o (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 (i h5
  h5)) h3)) h3)) h3) h3) h3)) (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3)) h3) h3)
  h3))) (o (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 (i h5 h3)) h3)) h3)) h3) h3) h3)) (s 2 (i (i (i (i h5 (i
  (i (i h5 h5) (i (i (i h5 h5) (i (i (i (i h5 h5) h3) h3) h3)) h3)) h3)) h3) h3) h3)))))

theorem part519 : tree Four.pass direction 22 (L (L (L (L (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan519
  decide +kernel

private def plan520 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5
  (i (i h5 (i h5 (i h5 h3))) h3)) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i (i h5 (i h5 (i h5
  (i h5 h5)))) h3)) h3)) h3) h3) h3)) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3)
  h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2
  (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3)
  h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i
  (i (i h5 h3) h3) h3) h4))))))

theorem part520 : tree Four.pass direction 22 (R (L (L (L (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan520
  decide +kernel

private def plan521 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i (i (i h5 h5) (i (i (i h5 (i h5 (i h5 h3))) h3) h3)) h3)) h3) h3) h3))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2
  (i (i (i (i h5 h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o
  (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3)
  h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part521 : tree Four.pass direction 22 (L (R (L (L (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan521
  decide +kernel

private def plan522 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part522 : tree Four.pass direction 22 (R (R (L (L (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan522
  decide +kernel

private def plan523 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part523 : tree Four.pass direction 22 (L (L (R (L (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan523
  decide +kernel

private def plan524 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part524 : tree Four.pass direction 22 (R (L (R (L (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan524
  decide +kernel

private def plan525 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part525 : tree Four.pass direction 22 (L (R (R (L (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan525
  decide +kernel

end D4
end Segments.Subdivision
