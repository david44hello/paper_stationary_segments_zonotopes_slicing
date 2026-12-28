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

private def plan161 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h4 h4)) h4) h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h2))) (o (s 2 (i (i (i
  h5 (i h4 h4)) h4) h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h2)))) (o (o (s 2 (i (i (i h5 (i h4 h4)) h4)
  h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h2))) (o (s 2 (i (i (i h5 (i (i h4 h4) h4)) h4) h2)) (s 2 (i (i (i
  h5 (i (i h4 h4) h4)) h4) h2))))) (o (o (o (s 2 (i (i (i h5 (i (i h4 h4) h4)) h4) h2)) (s 2 (i (i (i h5
  (i (i h4 h4) h4)) h4) h2))) (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2)))) (o (o (s 2
  (i (i (i h5 (i (i h5 h4) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2))) (o (s 2 (i (i (i h5
  h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2))))))

theorem part161 : tree Four.pass direction 24 (L (R (L (R (R (L (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan161
  decide +kernel

private def plan162 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h4 h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h4 h4) h4)) h4) h2))) (o (s 2
  (i (i (i h5 (i (i h5 h4) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2)))) (o (o (s 2 (i (i
  (i h5 (i (i h4 h4) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2))) (o (s 2 (i (i (i h5 (i (i
  h5 h4) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2))))) (o (o (o (s 2 (i (i (i h5 (i (i h5
  h4) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2))) (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i
  (i (i h5 (i (i h5 h4) h4)) h4) h2)))) (o (o (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2)) (s 2 (i (i (i
  h5 (i (i h5 h4) h4)) h4) h2))) (o (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5
  h3) h4)) h4) h2))))))

theorem part162 : tree Four.pass direction 24 (R (R (L (R (R (L (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan162
  decide +kernel

private def plan163 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 (i h4 h4))
  h4) h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h2)))) (o (o (s 2 (i (i (i h5 (i h4 h4)) h4) h4)) (s 2 (i (i
  (i h5 (i h4 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h4 h4)) h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4)
  h4))))) (o (o (o (s 2 (i (i (i h5 (i h4 h4)) h4) h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h2))) (o (s 2 (i
  (i (i h5 (i (i h4 h4) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h4)))) (o (o (s 2 (i (i (i
  h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4)
  h4)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h4))))))

theorem part163 : tree Four.pass direction 24 (L (L (R (R (R (L (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan163
  decide +kernel

private def plan164 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h4 h4)) h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4))) (o (s 2 (i (i (i
  h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 (i h5 h4)) h4)
  h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i
  h5 h4)) h4) h4))))) (o (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4)))
  (o (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h4)))) (o (o (s 2
  (i (i (i h5 (i (i h5 h4) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h4))) (o (s 2 (i (i (i h5
  (i (i h5 h4) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h5) h4)) h4) h4))))))

theorem part164 : tree Four.pass direction 24 (R (L (R (R (R (L (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan164
  decide +kernel

private def plan165 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h4))) (o
  (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h4)))) (o (o (s 2 (i
  (i (i h5 (i (i h5 h4) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h4))) (o (s 2 (i (i (i h5 (i
  (i h5 h4) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h4)) h4) h4))))) (o (o (o (s 2 (i (i (i h5 (i (i
  h5 h4) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5 h3) h4)) h4) h4))) (o (s 2 (i (i (i h5 (i (i h5 h3) h4))
  h4) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 (i (i h5 h3) h4)) h4)
  h4)) (s 2 (i (i (i h5 (i (i h5 h3) h4)) h4) h4))) (o (s 2 (i (i (i h5 (i (i h5 h3) h4)) h4) h4)) (s 2
  (i (i (i h5 (i (i h5 h3) h3)) h4) h4))))))

theorem part165 : tree Four.pass direction 24 (L (R (R (R (R (L (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan165
  decide +kernel

private def plan166 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h5) h4)) h4) h4))) (o
  (s 2 (i (i (i h5 (i (i h5 h3) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h4)) h4) h4)))) (o (o (s 2 (i
  (i (i h5 (i (i h5 h5) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h4)) h4) h4))) (o (s 2 (i (i (i h5 (i
  (i h5 h3) h4)) h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))))) (o (o (o (s 2 (i (i (i h5 (i (i
  h5 h3) h4)) h4) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i (i h5 h3) h3))
  h3) h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)))) (o (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3)
  h4)) (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4))) (o (s 2 (i (i (i h5 (i (i h5 h3) h3)) h3) h4)) (s 2
  (i (i (i h5 (i (i h5 h3) h3)) h3) h4))))))

theorem part166 : tree Four.pass direction 24 (R (R (R (R (R (L (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan166
  decide +kernel

private def plan167 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5
  h5) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2
  (i (i (i (i h5 h5) h3) h2) h2))))))

theorem part167 : tree Four.pass direction 24 (L (L (L (L (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan167
  decide +kernel

private def plan168 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5
  h5) h3) h4) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2
  (i (i (i (i h5 h5) h3) h4) h2))))))

theorem part168 : tree Four.pass direction 24 (R (L (L (L (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan168
  decide +kernel

private def plan169 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5
  h5) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)))) (o (o (s 2
  (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5))
  h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))))))

theorem part169 : tree Four.pass direction 24 (L (R (L (L (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan169
  decide +kernel

private def plan170 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h4)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5
  h5) h3) h4) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2)))
  (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2)))) (o (o (s 2
  (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5))
  h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2))))))

theorem part170 : tree Four.pass direction 24 (R (R (L (L (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan170
  decide +kernel

private def plan171 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i
  (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h4)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5
  h5) h3) h4) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2)))
  (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2)))) (o (o (s 2 (i (i (i (i
  h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2
  (i (i (i (i h5 h5) h3) h4) h2))))))

theorem part171 : tree Four.pass direction 24 (L (L (R (L (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan171
  decide +kernel

private def plan172 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2))) (o (s 2 (i (i (i (i h5
  h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2)))) (o (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i
  (i h5 h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))))) (o
  (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5
  h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2
  (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3)
  h4) h2))))))

theorem part172 : tree Four.pass direction 24 (R (L (R (L (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan172
  decide +kernel

private def plan173 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i
  (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h4)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5
  h5) h3) h4) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3)
  h4) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2))))
  (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2))) (o (s 2
  (i (i (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2))))))

theorem part173 : tree Four.pass direction 24 (L (R (R (L (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan173
  decide +kernel

end D4
end Segments.Subdivision
