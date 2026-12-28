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

private def plan219 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h2) h2) h2))))))

theorem part219 : tree Four.pass direction 24 (R (L (R (L (L (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan219
  decide +kernel

private def plan220 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h2) h2) h2))))))

theorem part220 : tree Four.pass direction 24 (L (R (R (L (L (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan220
  decide +kernel

private def plan221 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part221 : tree Four.pass direction 24 (R (R (R (L (L (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan221
  decide +kernel

private def plan222 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (s 2 (i (i (i (i (i h5 (i
  h5 (i (i (i h5 h5) h3) h3))) h3) h3) h2) h2))) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3))
  (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (s 2 (i (i (i (i (i h5 (i h5 (i (i (i h5 h3)
  h3) h3))) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h2) h2))) (o (o w3 w3) (s 2
  (i (i (i (i (i h5 (i (i h5 h5) (i (i (i (i h5 h3) h3) h3) h3))) h3) h3) h2) h2)))) (o (s 2 (i (i (i (i
  (i h5 (i (i h5 (i (i h5 (i h5 (i h5 (i h5 h5)))) h3)) h3)) h3) h3) h3) h2)) (o (s 2 (i (i (i (i (i h5
  (i (i h5 (i h5 h5)) h3)) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h2)
  h2))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (s 2 (i (i (i (i (i h5
  (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h2) h2))) (o (o w3 w3) (o w3 w3))))))

theorem part222 : tree Four.pass direction 26 (L (R (L (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan222
  decide +kernel

private def plan223 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i
  (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h2) h2) h2))))) (o (o (o w3 w3) (o w3 w3)) (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i
  (i h5 h3) h2) h2) h2))) (o w3 w3)))) (o (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i
  h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5
  h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2))
  (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3)
  h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2
  (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))))))

theorem part223 : tree Four.pass direction 25 (L (R (R (L (L (L (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan223
  decide +kernel

private def plan224 : Four.Guide :=
  (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i
  (i h5 h5) h3) h3) h2) h2))) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part224 : tree Four.pass direction 25 (R (R (R (L (L (L (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan224
  decide +kernel

private def plan225 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part225 : tree Four.pass direction 24 (L (L (L (L (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan225
  decide +kernel

private def plan226 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part226 : tree Four.pass direction 24 (R (L (L (L (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan226
  decide +kernel

private def plan227 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part227 : tree Four.pass direction 24 (L (R (L (L (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan227
  decide +kernel

private def plan228 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part228 : tree Four.pass direction 24 (R (R (L (L (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan228
  decide +kernel

private def plan229 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part229 : tree Four.pass direction 24 (L (L (R (L (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan229
  decide +kernel

private def plan230 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part230 : tree Four.pass direction 24 (R (L (R (L (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan230
  decide +kernel

private def plan231 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part231 : tree Four.pass direction 24 (L (R (R (L (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan231
  decide +kernel

end D4
end Segments.Subdivision
