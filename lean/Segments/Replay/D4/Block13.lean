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

private def plan130 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h2) h2) h2))))))

theorem part130 : tree Four.pass direction 24 (L (R (R (R (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan130
  decide +kernel

private def plan131 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h2) h2) h2))))))

theorem part131 : tree Four.pass direction 24 (R (R (R (R (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan131
  decide +kernel

private def plan132 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h2) h2)
  h2)) (s 2 (i (i (i (i h4 h5) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5
  h5) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h4 h2)) h2) h2) h2)))) (o (o (s 2 (i (i
  (i (i h5 (i h4 h2)) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i (i (i (i h5 (i h4
  h2)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h4 h2)) h2) h2) h2))))))

theorem part132 : tree Four.pass direction 24 (L (L (L (L (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan132
  decide +kernel

private def plan133 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h4 h5) h2) h2) h2)) (s 2 (i (i (i (i h4 h5) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h4 h5) h2) h2)
  h2)) (s 2 (i (i (i (i h4 h5) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5
  h5) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 (i h4 h2)) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2)))) (o (o (s 2 (i (i
  (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2))
  (s 2 (i (i (i (i h5 h5) h2) h2) h2))))))

theorem part133 : tree Four.pass direction 24 (R (L (L (L (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan133
  decide +kernel

private def plan134 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h4 h2)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h4 h2)) h2) h2) h2))) (o
  (s 2 (i (i (i (i h5 (i h4 h2)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h4 h2)) h2) h2) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h4 h2)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h4 h2)) h2) h2) h2))) (o (s 2 (i (i (i (i h5
  (i h4 h2)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h4 h2)) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h4 h2)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h4 h2)) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h4 h2)) h2) h2) h2)) (s 2 (i
  (i (i (i h5 (i h4 h4)) h2) h2) h2))) (o (s 2 (i (i (i (i h5 (i h4 h3)) h2) h2) h2)) (s 2 (i (i (i (i h5
  (i h4 h5)) h2) h2) h2))))))

theorem part134 : tree Four.pass direction 24 (L (R (L (L (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan134
  decide +kernel

private def plan135 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h4 h4)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h4 h4)) h2) h2) h2))) (o
  (s 2 (i (i (i (i h5 (i h4 h4)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h4 h4)) h2) h2) h2)))) (o (o (s 2 (i
  (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i (i (i (i h5 (i h4 h4))
  h2) h2) h2)) (s 2 (i (i (i (i h5 (i h4 h4)) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i h4 h4)) h2)
  h2) h2)) (s 2 (i (i (i (i h5 (i h4 h4)) h2) h2) h2))) (o (s 2 (i (i (i (i h5 (i h4 h5)) h2) h2) h2)) (s
  2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h4 h4)) h2) h2) h2)) (s 2 (i (i
  (i (i h5 (i h4 h5)) h2) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i
  h5 h5)) h3) h2) h2))))))

theorem part135 : tree Four.pass direction 24 (R (R (L (L (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan135
  decide +kernel

private def plan136 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h4 h5) h2) h2) h2)) (s 2 (i (i (i (i h4 h5) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h4 h5) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5
  h5) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2
  (i (i (i (i h5 h5) h3) h2) h2))))))

theorem part136 : tree Four.pass direction 24 (L (L (R (L (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan136
  decide +kernel

private def plan137 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5
  h5) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2
  (i (i (i (i h5 h5) h3) h2) h2))))))

theorem part137 : tree Four.pass direction 24 (R (L (R (L (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan137
  decide +kernel

private def plan138 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 (i h4 h4)) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3)
  h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i
  h5 h5) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i h4 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h4
  h5)) h3) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3)
  h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2)
  h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))))))

theorem part138 : tree Four.pass direction 24 (L (R (R (L (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan138
  decide +kernel

private def plan139 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5
  h5) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)))) (o (o (s 2
  (i (i (i (i h5 h5) h3) h2) h2)) (s 2 (i (i (i (i h5 h5) h3) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5))
  h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))))))

theorem part139 : tree Four.pass direction 24 (R (R (R (L (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan139
  decide +kernel

private def plan140 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h2) h2) h2))))))

theorem part140 : tree Four.pass direction 24 (L (L (L (R (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan140
  decide +kernel

private def plan141 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2))) (o
  (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5
  (i h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3))
  h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o
  (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part141 : tree Four.pass direction 24 (R (L (L (R (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan141
  decide +kernel

private def plan142 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part142 : tree Four.pass direction 24 (L (R (L (R (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan142
  decide +kernel

end D4
end Segments.Subdivision
