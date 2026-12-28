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

private def plan244 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 (i h5
  h3)) h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h2)) (s 2 (i
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h2)) (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i (i
  h5 h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i
  (i (i h5 h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i (i (i h5 h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2))))))

theorem part244 : tree Four.pass direction 26 (L (R (L (R (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan244
  decide +kernel

private def plan245 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i
  h5 (i h5 (i (i h5 (i h5 h5)) h3))) h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h2)))) (o (o (o (s 2 (i (i
  (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3)
  h3) h2))) (o (s 2 (i (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i (i h5 h5) h3) h3) h3) h3)) h3) h3) h3)
  h2)) (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) h3) h3) h3) h3) h2)))) (o (s 2 (i (i (i (i (i
  (i h5 (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3))) h3) h3) h3) h3) h2)) (o (s 2 (i (i (i (i (i
  (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)
  h2))))))

theorem part245 : tree Four.pass direction 25 (L (R (R (L (R (L (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan245
  decide +kernel

private def plan246 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 (i (i h5 h3) h3))
  h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i (i
  h5 h5) h3) h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3)
  h2)) (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h2)))) (o (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i
  (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h2)))))

theorem part246 : tree Four.pass direction 25 (R (R (R (L (R (L (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan246
  decide +kernel

private def plan247 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2))) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part247 : tree Four.pass direction 26 (L (L (R (R (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan247
  decide +kernel

private def plan248 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)))
  (o w3 (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2))
  (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h2) h2)) (s 2 (i (i
  (i (i (i h5 h5) h3) h3) h3) h2))))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 (s 2 (i (i (i (i (i h5 h3) h3)
  h3) h3) h2))) (o w3 w3)))) (o (o (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i
  h5 h5) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3)
  h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h5) h3) h3) h3)
  h2))) (o (s 2 (i (i (i (i (i h5 h5) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))))) (o
  (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o w3 (s
  2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i
  (i (i (i h5 h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h2)))))))

theorem part248 : tree Four.pass direction 25 (L (R (L (R (R (L (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan248
  decide +kernel

private def plan249 : Four.Guide :=
  (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))) (o w3 w3)))
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part249 : tree Four.pass direction 25 (R (R (L (R (R (L (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan249
  decide +kernel

private def plan250 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 (i h5 (i h5 (i h5 h3))))))) h3)
  h3) h3) h3) h2))) (o (o w3 w3) (o w3 w3))) (o (o (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 (i (i h5 h5)
  h3)))) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h3) h3) h2))) (o
  (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h2))
  (s 2 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i (i h5 (i (i h5
  h5) (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3))) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 (i (i
  h5 (i h5 (i h5 h3))) h3)) h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3)
  h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i (i h5 (i (i
  h5 h3) h3)) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3)
  h2))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))))))

theorem part250 : tree Four.pass direction 26 (L (R (R (R (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan250
  decide +kernel

private def plan251 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))))))

theorem part251 : tree Four.pass direction 26 (R (R (R (R (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan251
  decide +kernel

private def plan252 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5
  h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h2) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2
  (i (i (i (i h5 h3) h3) h3) h2))))))

theorem part252 : tree Four.pass direction 24 (L (L (L (L (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan252
  decide +kernel

private def plan253 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i
  (i (i (i h5 h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3)
  h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2
  (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3)
  h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))))))

theorem part253 : tree Four.pass direction 24 (R (L (L (L (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan253
  decide +kernel

private def plan254 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5
  h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2
  (i (i (i (i h5 h3) h3) h3) h2))))))

theorem part254 : tree Four.pass direction 24 (L (R (L (L (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan254
  decide +kernel

private def plan255 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i
  (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5
  h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))
  (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h3) h3) h2)) (s 2 (i (i (i (i h5 h3) h3) h3) h2))) (o (s 2 (i (i (i (i h5 h3) h3) h3) h2)) (s 2
  (i (i (i (i h5 h3) h3) h3) h2))))))

theorem part255 : tree Four.pass direction 24 (R (R (L (L (L (L (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan255
  decide +kernel

end D4
end Segments.Subdivision
