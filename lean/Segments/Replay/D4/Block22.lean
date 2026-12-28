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

private def plan232 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h3) h2))))))

theorem part232 : tree Four.pass direction 24 (R (R (R (L (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan232
  decide +kernel

private def plan233 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)))) (o (o (s 2
  (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3)
  h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part233 : tree Four.pass direction 24 (L (L (L (R (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan233
  decide +kernel

private def plan234 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part234 : tree Four.pass direction 24 (R (L (L (R (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan234
  decide +kernel

private def plan235 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)))) (o (o (s 2
  (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2))) (o (s 2 (i (i (i (i
  (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2))))) (o (o (o w3 w3) (o w3 w3)) (o
  (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2))) (o w3
  w3)))) (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)))) (o (o (s 2 (i
  (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3)
  h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3)
  h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2))) (o w3 (s 2 (i (i (i (i (i h5 h5) h3) h3) h2)
  h2)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)))))))

theorem part235 : tree Four.pass direction 25 (R (L (R (R (L (L (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan235
  decide +kernel

private def plan236 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5
  h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2
  (i (i (i (i h5 h3) h3) h2) h2))))))

theorem part236 : tree Four.pass direction 24 (L (L (R (R (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan236
  decide +kernel

private def plan237 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5
  h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2
  (i (i (i (i h5 h3) h3) h3) h2))))))

theorem part237 : tree Four.pass direction 24 (R (L (R (R (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan237
  decide +kernel

private def plan238 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i h5
  h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i
  (i (i (i h5 h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i
  (i h5 h5) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5)
  h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3)
  h2) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2)
  h2))))))

theorem part238 : tree Four.pass direction 24 (L (R (R (R (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan238
  decide +kernel

private def plan239 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5
  h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3)
  h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3)
  h2)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)))
  (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))))))

theorem part239 : tree Four.pass direction 24 (R (R (R (R (R (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan239
  decide +kernel

private def plan240 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 (i (i (i h5
  h5) (i (i (i h5 h3) h3) h3)) h3)) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 (i (i (i h5 h3) h3) h3))
  h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 (i (i (i h5 h3) h3) h3)) h3) h3) h3) h2)))) (o (o (o (s 2 (i (i
  (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3)
  h2) h2))) (o (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 (i (i h5 h5) h3))) h3)) h3) h3) h3) h2)) (s 2 (i (i
  (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h2)))) (o (s 2 (i (i (i (i (i (i h5 h5) (i (i (i h5 (i
  (i h5 h5) h3)) h3) h3)) h3) h3) h3) h2)) (o (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h2))
  (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h2))))))

theorem part240 : tree Four.pass direction 25 (L (L (L (L (R (L (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan240
  decide +kernel

private def plan241 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3)
  h3) h2))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 (i h5 h5))
  h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i
  h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i (i h5 (i h5 h5))
  h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) h3) h3) h3) h3) h2)))))

theorem part241 : tree Four.pass direction 25 (R (L (L (L (R (L (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan241
  decide +kernel

private def plan242 : Four.Guide :=
  (o (o (o (o (o w3 w3) (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 (i (i h5 h3) h3))) h3)) h3) h3) h3) h2)))
  (o (o w3 w3) (o w3 w3))) (o (o (s 2 (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h2))
  (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h2))) (o (o w3 w3) (s 2 (i (i (i (i (i h5 (i (i h5
  (i (i h5 h3) h3)) h3)) h3) h3) h3) h2))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part242 : tree Four.pass direction 25 (L (R (L (L (R (L (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan242
  decide +kernel

private def plan243 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 (i
  (i (i h5 h3) h3) h3)) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3)
  h2)) (s 2 (i (i (i (i (i h5 (i (i (i h5 h3) h3) h3)) h3) h3) h3) h2)))) (o (s 2 (i (i (i (i (i (i h5 (i
  h5 (i h5 (i h5 (i h5 h3))))) h3) h3) h3) h3) h2)) (o (s 2 (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3)
  h3)) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2))))) (o (o (o (o w3 w3) (s 2 (i
  (i (i (i (i h5 (i (i (i h5 (i h5 (i h5 h3))) h3) h3)) h3) h3) h3) h2))) (o (o w3 w3) (o w3 w3))) (o (o
  (s 2 (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h5)
  (i (i (i (i h5 h5) h3) h3) h3)) h3) h3) h3) h2))) (o (o w3 w3) (s 2 (i (i (i (i (i (i h5 h5) (i (i (i
  (i h5 (i h5 h3)) h3) h3) h3)) h3) h3) h3) h2))))))

theorem part243 : tree Four.pass direction 25 (R (R (L (L (R (L (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan243
  decide +kernel

end D4
end Segments.Subdivision
