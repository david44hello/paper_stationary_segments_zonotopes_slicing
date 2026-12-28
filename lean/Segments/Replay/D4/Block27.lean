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

private def plan290 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h2))))))

theorem part290 : tree Four.pass direction 24 (L (L (L (L (L (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan290
  decide +kernel

private def plan291 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h2))))))

theorem part291 : tree Four.pass direction 24 (R (L (L (L (L (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan291
  decide +kernel

private def plan292 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))
  (o w3 (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i
  (i (i (i h5 h3) h3) h3) h3) h2))))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o (s
  2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3)
  h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o w3 w3)) (o (o (s 2 (i (i (i (i (i h5 h3) h3)
  h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))))))

theorem part292 : tree Four.pass direction 25 (R (L (L (L (R (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan292
  decide +kernel

private def plan293 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h2))))))

theorem part293 : tree Four.pass direction 24 (L (L (R (L (L (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan293
  decide +kernel

private def plan294 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h2))))))

theorem part294 : tree Four.pass direction 24 (R (L (R (L (L (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan294
  decide +kernel

private def plan295 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2
  (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2))))))

theorem part295 : tree Four.pass direction 24 (L (R (R (L (L (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan295
  decide +kernel

private def plan296 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i
  (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i
  (i h5 h5) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i
  (i (i (i h5 h5) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4))) (o (s 2 (i (i
  (i (i (i (i h5 h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4))))))

theorem part296 : tree Four.pass direction 24 (R (R (R (L (L (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan296
  decide +kernel

private def plan297 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))))))

theorem part297 : tree Four.pass direction 26 (L (R (L (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan297
  decide +kernel

private def plan298 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3)
  h3) h2))) (o w3 w3)) (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5
  h5) h3) h3) h3) h3) h2))) (o w3 (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2))))) (o (o (o w3 w3)
  (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2)) (s
  2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2))
  (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3)
  h3) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4))))) (o (o (o w3 (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h2))) (o w3 w3)) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4))) (o w3 (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h4)))))))

theorem part298 : tree Four.pass direction 25 (L (R (R (L (R (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan298
  decide +kernel

private def plan299 : Four.Guide :=
  (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))))

theorem part299 : tree Four.pass direction 25 (R (R (R (L (R (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan299
  decide +kernel

private def plan300 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i
  (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i
  (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3)
  h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4))))))

theorem part300 : tree Four.pass direction 24 (L (L (L (L (R (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan300
  decide +kernel

end D4
end Segments.Subdivision
