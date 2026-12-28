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

private def plan256 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o
  (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i (i (i
  (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5
  h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3)
  h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i
  h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3)
  h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))))))

theorem part256 : tree Four.pass direction 24 (L (L (R (L (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan256
  decide +kernel

private def plan257 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h2)) (s 2 (i (i
  (i (i h5 (i (i h5 h5) h3)) h3) h3) h2))))))

theorem part257 : tree Four.pass direction 24 (R (L (R (L (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan257
  decide +kernel

private def plan258 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5
  h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2
  (i (i (i (i h5 h3) h3) h3) h2))))))

theorem part258 : tree Four.pass direction 24 (L (R (R (L (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan258
  decide +kernel

private def plan259 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5
  h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2
  (i (i (i (i h5 h3) h3) h3) h2))))))

theorem part259 : tree Four.pass direction 24 (R (R (R (L (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan259
  decide +kernel

private def plan260 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5
  h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2
  (i (i (i (i h5 h3) h3) h3) h2))))))

theorem part260 : tree Four.pass direction 24 (L (L (L (R (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan260
  decide +kernel

private def plan261 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5
  h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2
  (i (i (i (i h5 h3) h3) h3) h2))))))

theorem part261 : tree Four.pass direction 24 (R (L (L (R (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan261
  decide +kernel

private def plan262 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5
  h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s
  2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i
  (i (i h5 h5) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3)
  h3) h3) h2))))))

theorem part262 : tree Four.pass direction 24 (L (R (L (R (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan262
  decide +kernel

private def plan263 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3)
  h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3)
  h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s
  2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i
  (i (i (i h5 h5) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h2))))))

theorem part263 : tree Four.pass direction 24 (R (R (L (R (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan263
  decide +kernel

private def plan264 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5
  h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)))) (o (o (s 2 (i (i
  (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3)
  h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))))))

theorem part264 : tree Four.pass direction 24 (L (L (R (R (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan264
  decide +kernel

private def plan265 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5
  h5) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3)
  h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3)
  h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))))))

theorem part265 : tree Four.pass direction 24 (R (L (R (R (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan265
  decide +kernel

private def plan266 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))) (o
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i h5
  h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h2))))))

theorem part266 : tree Four.pass direction 24 (L (R (R (R (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan266
  decide +kernel

private def plan267 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))) (o
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h2)))) (o (o
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h2))) (o (s 2
  (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h2))))) (o
  (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h2)))
  (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h2))) (o (s
  2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h2))))))

theorem part267 : tree Four.pass direction 24 (R (R (R (R (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan267
  decide +kernel

end D4
end Segments.Subdivision
