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

private def plan723 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i
  (i h5 h5) h3)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3)
  h3) h3) h3) h3) h3)) (o w3 w3)))) (o (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i (i h5 h3)
  h3)) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3)
  h3) h3) h3) h3) h3)) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part723 : tree Four.pass direction 22 (L (R (L (R (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan723
  decide +kernel

private def plan724 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i (i (i (i h5 h5) (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i
  (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3) h3)) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (s 3 (i (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3) h3)) (o w3
  w3)) (o (s 3 (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3)) (o w3 w3))) (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part724 : tree Four.pass direction 22 (R (R (L (R (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan724
  decide +kernel

private def plan725 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)
  h3) h3)))))

theorem part725 : tree Four.pass direction 21 (L (L (L (R (R (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan725
  decide +kernel

private def plan726 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i (i (i (i h5 (i h5 h5))
  h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 h3)
  h3) h3) h3) h3) h3) h3) h3))))) (o (o (s 3 (i (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3) h3) h3) h3))) (o (o (s 3
  (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3) h3))))))

theorem part726 : tree Four.pass direction 21 (R (L (L (R (R (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan726
  decide +kernel

private def plan727 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3)) w3) (o (s 3 (i (i (i (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3) h3)) w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (s 3 (i (i
  (i (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3) h3) h3) h3)) w3) (o (o (s 3 (i (i
  (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i (i (i h5 h3)
  h3) h3) h3) h3) h3) h3) h3) h3) h3))) w3)) (o (o w3 w3) (o w3 w3))))

theorem part727 : tree Four.pass direction 22 (R (L (R (R (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan727
  decide +kernel

private def plan728 : Four.Guide :=
  (o (o (o (o (o (o (s 3 (i (i (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3) h3)) (o w3
  w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3)
  (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o w3 w3))) (o (o w3 w3) (o
  w3 w3))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3)))) (o (o w3 w3) (o w3 w3)))))

theorem part728 : tree Four.pass direction 23 (R (R (R (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan728
  decide +kernel

private def plan729 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i (i h5 (i (i
  h5 h3) h3)) h3)) h3)) h3) h3) h3) h3) h3)) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3))))) (o (o (s 3
  (i (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i
  (i (i h5 (i h5 (i h5 (i h5 h5)))) h3) h3)) h3) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i
  h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5
  h5) h3) h3)) h3) h3) h3) h3) h3))))))

theorem part729 : tree Four.pass direction 21 (L (L (L (L (L (L (R (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan729
  decide +kernel

private def plan730 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3)
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3) h3)))) (o
  (o (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3) h3)) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i
  (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h3) h3) h3)) (o w3 w3))) (o (o (o w3 w3)
  (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part730 : tree Four.pass direction 21 (R (L (L (L (L (L (R (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan730
  decide +kernel

private def plan731 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5
  (i (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i
  h5 h3)) h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i (i h5 h5)
  h3)) h3) h3)) h3) h3) h3) h3) h3)) (o w3 w3)))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i (i h5 (i h5
  h5)) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i (i h5 h5) h3)) h3)
  h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) h3) h3) h3) h3)
  h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i (i h5 (i h5 (i h5 (i (i h5 h3) h3)))) h3) h3)
  h3)) h3) h3) h3) h3) h3)) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part731 : tree Four.pass direction 21 (L (R (L (L (L (L (R (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan731
  decide +kernel

private def plan732 : Four.Guide :=
  (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))))

theorem part732 : tree Four.pass direction 21 (R (R (L (L (L (L (R (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan732
  decide +kernel

private def plan733 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part733 : tree Four.pass direction 23 (R (L (L (L (R (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan733
  decide +kernel

end D4
end Segments.Subdivision
