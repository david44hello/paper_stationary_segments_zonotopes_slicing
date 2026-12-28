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

private def plan153 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h4) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h3) h2) h2)) (s 2 (i (i (i h5 h3) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h3) h2) h2)) (s 2
  (i (i (i h5 h3) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s
  2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))))) (o (o (o
  (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h3) h2) h2))) (o (s 2 (i (i (i h5 h3) h2) h2)) (s 2 (i
  (i (i h5 h3) h2) h2)))) (o (o (s 2 (i (i (i h5 h3) h2) h2)) (s 2 (i (i (i h5 h3) h2) h2))) (o (s 2 (i
  (i (i h5 h3) h2) h2)) (s 2 (i (i (i h5 h3) h2) h2)))))))

theorem part153 : tree Four.pass direction 25 (R (L (R (L (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan153
  decide +kernel

private def plan154 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h4) h2)))
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h4) h2))))) (o (o (o (s 2 (i (i (i h5 h4) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2
  (i (i (i h5 h4) h4) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s
  2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))))) (o (o (o
  (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i
  (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i
  (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))))))

theorem part154 : tree Four.pass direction 25 (L (R (R (L (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan154
  decide +kernel

private def plan155 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h2)
  h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2))))) (o (o (o (s 2 (i (i (i h5 h3) h2)
  h2)) (s 2 (i (i (i h5 h3) h4) h2))) (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2)))) (o
  (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2))) (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2
  (i (i (i h5 h3) h4) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))
  (o (s 2 (i (i (i h5 (i h4 h4)) h4) h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h2)))) (o (o (s 2 (i (i (i h5
  h4) h4) h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h2))) (o (s 2 (i (i (i h5 (i h4 h4)) h4) h2)) (s 2 (i (i
  (i h5 (i h4 h4)) h4) h2))))) (o (o (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2))) (o
  (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2)))) (o (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2
  (i (i (i h5 h3) h4) h2))) (o (s 2 (i (i (i h5 h3) h4) h2)) (s 2 (i (i (i h5 h3) h4) h2)))))))

theorem part155 : tree Four.pass direction 25 (R (R (R (L (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan155
  decide +kernel

private def plan156 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))))) (o (o (o (s 2 (i (i (i h5 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2
  (i (i (i h5 h4) h4) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s
  2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))))) (o (o (o
  (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i
  (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i
  (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))))))

theorem part156 : tree Four.pass direction 25 (L (L (L (R (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan156
  decide +kernel

private def plan157 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))))) (o (o (o (s 2 (i (i (i h5 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2
  (i (i (i h5 h4) h4) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s
  2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))))) (o (o (o
  (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i
  (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i
  (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))))))

theorem part157 : tree Four.pass direction 25 (R (L (L (R (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan157
  decide +kernel

private def plan158 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))))) (o (o (o (s 2 (i (i (i h5 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2
  (i (i (i h5 h4) h4) h4)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s
  2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))))) (o (o (o
  (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i
  (i (i h5 h4) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i
  (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))))))

theorem part158 : tree Four.pass direction 25 (L (R (L (R (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan158
  decide +kernel

private def plan159 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h4)))
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h4))))) (o (o (o (s 2 (i (i (i h5 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2
  (i (i (i h5 h4) h4) h4)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s
  2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))))) (o (o (o
  (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 (i h4 h4)) h4) h4)) (s
  2 (i (i (i h5 (i h4 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4)
  h4))) (o (s 2 (i (i (i h5 (i h4 h4)) h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4)))))))

theorem part159 : tree Four.pass direction 25 (R (R (L (R (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan159
  decide +kernel

private def plan160 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))))) (o (o (o (s 2 (i (i (i h5 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 (i h4 h4)) h4) h2))
  (s 2 (i (i (i h5 (i h4 h4)) h4) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4)
  h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4)
  h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4)
  h2))))) (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h2))) (o (s 2 (i (i (i
  h5 (i h4 h4)) h4) h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h2)))) (o (o (s 2 (i (i (i h5 (i h4 h4)) h4)
  h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h2))) (o (s 2 (i (i (i h5 (i h4 h4)) h4) h2)) (s 2 (i (i (i h5 (i
  (i h4 h4) h4)) h4) h2)))))))

theorem part160 : tree Four.pass direction 25 (L (L (R (R (L (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan160
  decide +kernel

end D4
end Segments.Subdivision
