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

private def plan713 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i
  h5 (i h5 (i h5 (i h5 h3)))) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 (i h5
  h3)))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i (i h5 h5) (i (i (i h5 h3) h3)
  h3)))) h3) h3) h3) h3) h3) h3)))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (s 3 (i
  (i (i (i (i (i (i h5 (i h5 (i (i h5 (i h5 h5)) h3))) h3) h3) h3) h3) h3) h3)) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part713 : tree Four.pass direction 21 (R (R (R (R (R (L (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan713
  decide +kernel

private def plan714 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5
  h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))))))

theorem part714 : tree Four.pass direction 22 (L (L (L (L (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan714
  decide +kernel

private def plan715 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)))) (o (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))) (o (s 3
  (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))))) (o
  (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3)
  h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3)
  h3) h3) h3) h3) h3))))))

theorem part715 : tree Four.pass direction 22 (R (L (L (L (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan715
  decide +kernel

private def plan716 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))
  (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))))))

theorem part716 : tree Four.pass direction 22 (L (R (L (L (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan716
  decide +kernel

private def plan717 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))
  (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))))))

theorem part717 : tree Four.pass direction 22 (R (R (L (L (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan717
  decide +kernel

private def plan718 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) w3) (o (s 3 (i (i (i (i (i
  (i h5 h3) h3) h3) h3) h3) h3)) w3))) (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s
  3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3)) w3) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3)))))

theorem part718 : tree Four.pass direction 23 (L (R (L (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan718
  decide +kernel

private def plan719 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  (i h5 h5) h3) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3)
  h3) h3) h3)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3)))))

theorem part719 : tree Four.pass direction 23 (R (R (L (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan719
  decide +kernel

private def plan720 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5)
  h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  (i (i h5 h5) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i
  (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)
  h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i
  (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i (i (i h5
  (i h5 h5)) h3) h3)) h3) h3) h3) h3) h3) h3))))))

theorem part720 : tree Four.pass direction 22 (L (L (L (R (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan720
  decide +kernel

private def plan721 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i
  (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)))))

theorem part721 : tree Four.pass direction 21 (L (R (L (L (R (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan721
  decide +kernel

private def plan722 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  (i h5 h3) h3) h3) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i
  (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))))) (o (o
  (s 3 (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3) h3))))))

theorem part722 : tree Four.pass direction 21 (R (R (L (L (R (R (L (L (L (R (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan722
  decide +kernel

end D4
end Segments.Subdivision
