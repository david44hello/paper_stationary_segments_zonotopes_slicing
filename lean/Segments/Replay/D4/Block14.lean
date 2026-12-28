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

private def plan143 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part143 : tree Four.pass direction 24 (R (R (L (R (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan143
  decide +kernel

private def plan144 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h3)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2)) (s 2 (i
  (i (i (i h5 (i h5 h5)) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5
  h3)) h3) h2) h2))))))

theorem part144 : tree Four.pass direction 24 (L (L (R (R (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan144
  decide +kernel

private def plan145 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h5)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h2) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2)
  h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2)) (s 2
  (i (i (i (i h5 (i h5 h3)) h3) h2) h2))))))

theorem part145 : tree Four.pass direction 24 (R (L (R (R (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan145
  decide +kernel

private def plan146 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part146 : tree Four.pass direction 24 (L (R (R (R (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan146
  decide +kernel

private def plan147 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2))) (o (s 2
  (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5
  h3)) h3) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2))
  (s 2 (i (i (i (i h5 (i h5 h3)) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i
  (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i
  (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part147 : tree Four.pass direction 24 (R (R (R (R (R (R (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan147
  decide +kernel

private def plan148 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2)
  h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))
  (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2
  (i (i (i h5 h4) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2)))
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h4 h4) h2) h2)) (s
  2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))))) (o (o (o
  (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i
  (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i
  (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))))))

theorem part148 : tree Four.pass direction 25 (L (L (L (L (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan148
  decide +kernel

private def plan149 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2
  (i (i (i h5 h4) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s
  2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))))) (o (o (o
  (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i
  (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i
  (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))))))

theorem part149 : tree Four.pass direction 25 (R (L (L (L (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan149
  decide +kernel

private def plan150 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h4) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2
  (i (i (i h5 h4) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s
  2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))))) (o (o (o
  (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i
  (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i
  (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))))))

theorem part150 : tree Four.pass direction 25 (L (R (L (L (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan150
  decide +kernel

private def plan151 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h4) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2
  (i (i (i h5 h4) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h4) h2)))
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s
  2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))))) (o (o (o
  (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i
  (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i
  (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))))))

theorem part151 : tree Four.pass direction 25 (R (R (L (L (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan151
  decide +kernel

private def plan152 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h4) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2
  (i (i (i h5 h4) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s
  2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))))) (o (o (o
  (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i
  (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i
  (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))))))

theorem part152 : tree Four.pass direction 25 (L (L (R (L (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan152
  decide +kernel

end D4
end Segments.Subdivision
