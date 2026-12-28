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

private def plan654 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i
  h5 h5)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3))
  (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5
  (i h5 h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i (i h5
  h3) h3)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 h5) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3) h3) h3) h3)
  h3))))))

theorem part654 : tree Four.pass direction 22 (R (R (R (L (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan654
  decide +kernel

private def plan655 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i
  (i (i (i h5 h5) h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i h5 h5)
  h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)
  h3))) (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3) h3))))))

theorem part655 : tree Four.pass direction 22 (L (L (L (R (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan655
  decide +kernel

private def plan656 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h5)
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i
  (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)
  h3)) (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)
  h3))) (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i
  (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))
  (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))))))

theorem part656 : tree Four.pass direction 22 (R (L (L (R (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan656
  decide +kernel

private def plan657 : Four.Guide :=
  (o (o (o (o (o w3 (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))) (o w3 w3)) (o (o (s 2 (i
  (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)
  h3))) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o (s 2 (i (i (i (i (i
  (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))) (o w3
  (s 2 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i (i (i
  h5 h5) h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)))
  (o (s 2 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i (i (i h5 h3)
  h3) h3) h3) h3) h3) h3) h3))))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part657 : tree Four.pass direction 23 (R (L (R (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan657
  decide +kernel

private def plan658 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3)
  h3) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3) h3))))) (o (o (o (s 2
  (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3) h3))) (o (s 2 (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i
  (i h5 h3) h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)
  h3) h3))))))

theorem part658 : tree Four.pass direction 22 (L (L (R (R (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan658
  decide +kernel

private def plan659 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 h5)
  h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i
  (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3) h3) h3)) (o (s 3 (i (i (i (i (i (i (i h5 h3)
  h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3) h3)))) (o (s 3 (i
  (i (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) h3) h3) h3) h3) h3)
  h3) h3)) (o (s 3 (i (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3))))))

theorem part659 : tree Four.pass direction 21 (L (R (L (R (R (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan659
  decide +kernel

private def plan660 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i (i
  (i h5 h5) h3) h3) h3) h3) h3) h3) h3) h3)) (o (s 3 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i
  (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3)) (s
  3 (i (i (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i
  (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 (i h5
  h3)) h3) h3) h3)) h3) h3) h3) h3) h3) h3) h3)) (o w3 w3)))))

theorem part660 : tree Four.pass direction 21 (R (R (L (R (R (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan660
  decide +kernel

private def plan661 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i
  (i h5 h3) h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3) h3) h3) h3) h3) h3)
  h3))))) (o (o (o w3 (s 3 (i (i (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3) h3) h3))) (o
  w3 w3)) (o (o (s 3 (i (i (i (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3) h3) h3) h3)) (o
  (s 3 (i (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3) h3)) w3)) (o w3 w3))))

theorem part661 : tree Four.pass direction 22 (L (R (R (R (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan661
  decide +kernel

private def plan662 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3) h3)))) (o (o
  (s 3 (i (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3) h3) h3)))))
  (o (o (o (s 3 (i (i (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3) h3) h3)) (o w3
  w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (s 3 (i
  (i (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i (i
  (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3) h3) h3) h3))) (o (o w3 w3) (o w3 w3))) (o w3 (o w3 w3))) (o (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) w3) (o (o w3 w3) w3)))))

theorem part662 : tree Four.pass direction 22 (R (R (R (R (R (L (L (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan662
  decide +kernel

end D4
end Segments.Subdivision
