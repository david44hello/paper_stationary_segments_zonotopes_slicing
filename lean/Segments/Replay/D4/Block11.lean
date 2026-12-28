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

private def plan109 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2
  (i (i (i h5 h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s
  2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o
  (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i
  (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i
  (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))))))

theorem part109 : tree Four.pass direction 25 (R (L (L (R (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan109
  decide +kernel

private def plan110 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2)
  h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))
  (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2
  (i (i (i h5 h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))
  (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s
  2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))))) (o (o (o
  (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i
  (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i
  (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))))))

theorem part110 : tree Four.pass direction 25 (L (R (L (R (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan110
  decide +kernel

private def plan111 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2
  (i (i (i h5 h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s
  2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o
  (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i
  (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i
  (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))))))

theorem part111 : tree Four.pass direction 25 (R (R (L (R (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan111
  decide +kernel

private def plan112 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))
  (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h4
  h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i
  (i (i (i h4 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2)
  h2) h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))))) (o (o (o (o
  (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i
  (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i
  (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s
  2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h4) h2) h2)
  h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2)))))))

theorem part112 : tree Four.pass direction 25 (L (L (R (R (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan112
  decide +kernel

private def plan113 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h4 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h4) h2) h2) h2))) (o (s 2 (i (i (i (i h4 h5) h2) h2) h2)) (s 2
  (i (i (i (i h4 h5) h2) h2) h2))))))

theorem part113 : tree Four.pass direction 24 (L (R (L (R (R (L (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan113
  decide +kernel

private def plan114 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h4) h2) h2) h2))) (o (s 2 (i (i (i
  (i h4 h4) h2) h2) h2)) (s 2 (i (i (i (i h4 h4) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h4 h4) h2) h2)
  h2)) (s 2 (i (i (i (i h4 h4) h2) h2) h2))) (o (s 2 (i (i (i (i h4 h4) h2) h2) h2)) (s 2 (i (i (i (i h4
  h4) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h4 h4) h2) h2) h2)) (s 2 (i (i (i (i h4 h4) h2) h2) h2)))
  (o (s 2 (i (i (i (i h4 h5) h2) h2) h2)) (s 2 (i (i (i (i h4 h5) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h4 h4) h2) h2) h2)) (s 2 (i (i (i (i h4 h4) h2) h2) h2))) (o (s 2 (i (i (i (i h4 h5) h2) h2) h2)) (s 2
  (i (i (i (i h4 h5) h2) h2) h2))))))

theorem part114 : tree Four.pass direction 24 (R (R (L (R (R (L (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan114
  decide +kernel

private def plan115 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2
  (i (i (i h5 h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s
  2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))))) (o (o (o
  (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i
  (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i
  (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))))))

theorem part115 : tree Four.pass direction 25 (L (R (R (R (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan115
  decide +kernel

private def plan116 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i (i h4 h4)
  h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2)
  h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i
  h4 h4) h2) h2) h2)) (s 2 (i (i (i (i h4 h4) h2) h2) h2))) (o (s 2 (i (i (i (i h4 h5) h2) h2) h2)) (s 2
  (i (i (i (i h4 h5) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h4 h4) h2) h2) h2)) (s 2 (i (i (i (i h4 h5)
  h2) h2) h2))) (o (s 2 (i (i (i (i h4 h5) h2) h2) h2)) (s 2 (i (i (i (i h4 h5) h2) h2) h2)))))) (o (o (o
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2
  (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2
  (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h3) h2) h2)) (s 2
  (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i (i h4 h5) h3) h2) h2)) (s 2 (i (i (i (i h4 h5) h3) h2)
  h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i (i h4 h5)
  h3) h2) h2)) (s 2 (i (i (i h5 h3) h2) h2)))))))

theorem part116 : tree Four.pass direction 25 (R (R (R (R (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan116
  decide +kernel

end D4
end Segments.Subdivision
