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

private def plan117 : Four.Guide :=
  (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o w2 (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5
  h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2)
  h2) h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))))) (o (o (o (o
  (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i
  (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i
  (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h4 h2)
  h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i
  (i (i h4 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2)
  h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))))))

theorem part117 : tree Four.pass direction 25 (L (L (L (L (R (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan117
  decide +kernel

private def plan118 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h4 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part118 : tree Four.pass direction 24 (L (R (L (L (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan118
  decide +kernel

private def plan119 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h4 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part119 : tree Four.pass direction 24 (R (R (L (L (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan119
  decide +kernel

private def plan120 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h4 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part120 : tree Four.pass direction 24 (L (L (R (L (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan120
  decide +kernel

private def plan121 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h4 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part121 : tree Four.pass direction 24 (R (L (R (L (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan121
  decide +kernel

private def plan122 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part122 : tree Four.pass direction 24 (L (R (R (L (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan122
  decide +kernel

private def plan123 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5
  (i h4 h2)) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2)
  h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i
  (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))))))

theorem part123 : tree Four.pass direction 24 (R (R (R (L (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan123
  decide +kernel

private def plan124 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part124 : tree Four.pass direction 24 (L (L (L (R (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan124
  decide +kernel

private def plan125 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part125 : tree Four.pass direction 24 (R (L (L (R (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan125
  decide +kernel

private def plan126 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part126 : tree Four.pass direction 24 (L (R (L (R (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan126
  decide +kernel

private def plan127 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h2) h2) h2))))))

theorem part127 : tree Four.pass direction 24 (R (R (L (R (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan127
  decide +kernel

private def plan128 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h2) h2) h2))))))

theorem part128 : tree Four.pass direction 24 (L (L (R (R (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan128
  decide +kernel

private def plan129 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h2) h2) h2))))))

theorem part129 : tree Four.pass direction 24 (R (L (R (R (L (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan129
  decide +kernel

end D4
end Segments.Subdivision
