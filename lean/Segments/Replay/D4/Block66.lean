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

private def plan703 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i
  (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)))) (o (o
  (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h3))))))

theorem part703 : tree Four.pass direction 22 (L (L (L (R (L (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan703
  decide +kernel

private def plan704 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3)
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5
  (i h5 h5)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i
  h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s
  3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3))))))

theorem part704 : tree Four.pass direction 22 (R (L (L (R (L (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan704
  decide +kernel

private def plan705 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5
  h5) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5
  h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3)
  h3))))))

theorem part705 : tree Four.pass direction 22 (L (R (L (R (L (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan705
  decide +kernel

private def plan706 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5
  (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3)
  h3)))))

theorem part706 : tree Four.pass direction 21 (L (R (R (L (R (L (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan706
  decide +kernel

private def plan707 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 (i h5 (i h5 h3))) h3) h3)) h3) h3) h3) h3) h3)))) (o (o
  (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5
  (i h5 h3)) h3) h3)) h3) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5
  (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h3) h3) h3)) h3) h3) h3)
  h3) h3))))))

theorem part707 : tree Four.pass direction 21 (R (R (R (L (R (L (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan707
  decide +kernel

private def plan708 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5
  h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3)
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3))))))

theorem part708 : tree Four.pass direction 22 (L (L (R (R (L (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan708
  decide +kernel

private def plan709 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s
  3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))
  (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5
  h5) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3)
  h3))))))

theorem part709 : tree Four.pass direction 22 (R (L (R (R (L (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan709
  decide +kernel

private def plan710 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i
  (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h3) h3)
  h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h5 h3) h3) h3) h3) h3)) h3)
  h3) h3) h3) h3)))))

theorem part710 : tree Four.pass direction 21 (L (L (R (R (R (L (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan710
  decide +kernel

private def plan711 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i (i h5 h5) h3) h3) h3)) h3) h3) h3) h3) h3)) (o (s 3
  (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h3)
  h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h3) h3) h3)) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i
  (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5
  h5)) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i
  (i h5 h3) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3)
  h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i
  h5 h3) h3) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 (i h5 (i h5
  h5)))))) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 (i h5 h3))))) h3)
  h3) h3) h3) h3) h3)) (o w3 w3)))))

theorem part711 : tree Four.pass direction 21 (R (L (R (R (R (L (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan711
  decide +kernel

private def plan712 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5
  (i h5 h5))) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 (i (i h5 (i (i
  h5 h3) h3)) h3))))) h3) h3) h3) h3) h3) h3)) (o (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3))))) (o (o (s 3 (i (i (i (i (i (i
  (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i (i h5 (i (i h5
  h5) h3)) h3))) h3) h3) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i
  (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i (i
  h5 h3) h3))) h3) h3) h3) h3) h3) h3))))))

theorem part712 : tree Four.pass direction 21 (L (R (R (R (R (L (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan712
  decide +kernel

end D4
end Segments.Subdivision
