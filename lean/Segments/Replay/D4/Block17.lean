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

private def plan174 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i
  (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h4)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5
  h5) h3) h4) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5))
  h3) h4) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4)
  h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i
  (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2))))))

theorem part174 : tree Four.pass direction 24 (R (R (R (L (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan174
  decide +kernel

private def plan175 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h2) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2)
  h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2)) (s 2
  (i (i (i (i h5 (i h5 h3)) h3) h2) h2))))))

theorem part175 : tree Four.pass direction 24 (L (L (L (R (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan175
  decide +kernel

private def plan176 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h4) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4)
  h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2)) (s 2
  (i (i (i (i h5 (i h5 h3)) h3) h4) h2))))))

theorem part176 : tree Four.pass direction 24 (R (L (L (R (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan176
  decide +kernel

private def plan177 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h3)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h3)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3)
  h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2)) (s 2 (i (i (i (i h5
  (i h5 h3)) h3) h4) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h4) h2)) (s 2 (i (i (i (i h5 h3) h3) h4)
  h2))))))

theorem part177 : tree Four.pass direction 24 (L (R (L (R (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan177
  decide +kernel

private def plan178 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h3)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h3)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h3)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3)
  h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2
  (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))))

theorem part178 : tree Four.pass direction 24 (R (R (L (R (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan178
  decide +kernel

private def plan179 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h3)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h3)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h4) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4)
  h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2
  (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))))

theorem part179 : tree Four.pass direction 24 (L (L (R (R (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan179
  decide +kernel

private def plan180 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h4) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h5)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h5)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3)
  h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2
  (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))))

theorem part180 : tree Four.pass direction 24 (R (L (R (R (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan180
  decide +kernel

private def plan181 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h4) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3)
  h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2
  (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))))

theorem part181 : tree Four.pass direction 24 (L (R (R (R (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan181
  decide +kernel

private def plan182 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3)
  h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2
  (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))))

theorem part182 : tree Four.pass direction 24 (R (R (R (R (L (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan182
  decide +kernel

private def plan183 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5)
  h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2)))) (o (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i (i
  h5 h3) h4) h2))) (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2))))) (o (o (o (s 2 (i (i
  (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h4) h2))
  (s 2 (i (i (i (i h5 h5) h3) h4) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5
  h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2)))))) (o
  (o (o (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2))) (o (s 2 (i (i (i h5 h3) h4) h2))
  (s 2 (i (i (i h5 h3) h4) h2)))) (o (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2))) (o
  (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h4)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5
  h5) h3) h4) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o
  (s 2 (i (i (i (i h5 h5) h3) h3) h2)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))))))

theorem part183 : tree Four.pass direction 25 (L (L (L (R (R (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan183
  decide +kernel

private def plan184 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i
  (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h4)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5
  h5) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h4) h2)))
  (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2)))) (o (o (s 2
  (i (i (i (i h5 h5) h3) h3) h2)) (s 2 (i (i (i (i h5 h5) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5))
  h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2))))))

theorem part184 : tree Four.pass direction 24 (L (R (L (L (R (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan184
  decide +kernel

end D4
end Segments.Subdivision
