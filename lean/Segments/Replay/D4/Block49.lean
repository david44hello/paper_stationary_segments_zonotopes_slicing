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

private def plan526 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part526 : tree Four.pass direction 22 (R (R (R (L (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan526
  decide +kernel

private def plan527 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part527 : tree Four.pass direction 22 (L (L (L (R (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan527
  decide +kernel

private def plan528 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part528 : tree Four.pass direction 22 (R (L (L (R (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan528
  decide +kernel

private def plan529 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5
  h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3)
  h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3)
  h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))))

theorem part529 : tree Four.pass direction 22 (L (R (L (R (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan529
  decide +kernel

private def plan530 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3)
  h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s
  2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i
  (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5
  h5) h3) h3) h3) h4))))))

theorem part530 : tree Four.pass direction 22 (R (R (L (R (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan530
  decide +kernel

private def plan531 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2
  (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5
  h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))))

theorem part531 : tree Four.pass direction 22 (L (L (R (R (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan531
  decide +kernel

private def plan532 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h3) h3)
  h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 3 (i
  (i (i (i (i h5 h5) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 3 (i (i
  (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 3 (i (i (i (i (i h5
  h5) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3)
  h3))))))

theorem part532 : tree Four.pass direction 22 (R (L (R (R (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan532
  decide +kernel

private def plan533 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h4)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part533 : tree Four.pass direction 22 (L (R (R (R (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan533
  decide +kernel

private def plan534 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)))) (o (o
  (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3))) (o (s 3
  (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3))))) (o
  (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i
  (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part534 : tree Four.pass direction 22 (R (R (R (R (R (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan534
  decide +kernel

private def plan535 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3) h4)) (s 2 (i (i (i
  (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3)) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) h3)
  h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i h5 (i h5 h3))))) h3) h3) h3) h3))) (o (s 2 (i (i (i
  (i (i h5 (i h5 (i h5 (i h5 (i h5 (i h5 (i (i h5 h3) h3))))))) h3) h3) h3) h3)) (o (s 2 (i (i (i (i h5
  h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))))

theorem part535 : tree Four.pass direction 22 (L (L (L (L (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan535
  decide +kernel

private def plan536 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2
  (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i
  (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))))

theorem part536 : tree Four.pass direction 22 (R (L (L (L (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan536
  decide +kernel

private def plan537 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 (i h5 (i h5 (i (i h5 h5) h3)))) h3) h3) h3) h3)) (o (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h5)
  h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h5) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i
  (i (i (i h5 h5) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5
  h5) h3) h3) h3) h4))))))

theorem part537 : tree Four.pass direction 22 (L (R (L (L (L (R (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan537
  decide +kernel

end D4
end Segments.Subdivision
