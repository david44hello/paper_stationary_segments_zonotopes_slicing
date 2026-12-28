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

private def plan208 : Four.Guide :=
  (o (o (o (o (o p p) (o p p)) (o (o p (s 2 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h2) h2)))
  (o p w3))) (o (o (o p p) (o p p)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o (s 2 (i (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2) h2))) (o w3 w3)) (o
  (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2)
  h2))) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part208 : tree Four.pass direction 27 (R (L (R (R (L (L (R (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan208
  decide +kernel

private def plan209 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i
  h5 (i h5 h5)) h3) h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h2) h2)) (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h2) h2)) (s 2 (i (i
  (i (i (i (i h5 h5) h3) h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2))
  (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2)
  h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2))))))

theorem part209 : tree Four.pass direction 26 (L (L (R (R (R (L (L (R (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan209
  decide +kernel

private def plan210 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h2) h2))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h2) h2)))) (o (o (s 2 (i
  (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)
  h2))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h2))))) (o
  (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h2)
  h2))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3)
  h2) h2)))) (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h2))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h5)
  h3) h3) h3) h3) h2))))))

theorem part210 : tree Four.pass direction 26 (R (L (R (R (R (L (L (R (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan210
  decide +kernel

private def plan211 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h2) h2))) (o w3 w3)) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i
  (i h5 h3) h3) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i
  (i (i h5 h3) h3) h3) h3) h2) h2))))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o
  (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2)))
  (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h2)))) (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h2))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h2))))) (o (o (o w3 (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2))) (o w3 w3)) (o (o (s
  2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h2))) (o
  w3 w3)))))

theorem part211 : tree Four.pass direction 27 (R (R (R (R (L (L (R (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan211
  decide +kernel

private def plan212 : Four.Guide :=
  (o (o (o (o p p) (o p p)) (o (o (o p (o p p)) (o (o p (o p p)) (o p (o (o p p) (o p p))))) (o (o (o p
  p) (o p p)) (o (o p (o (o p p) (o p p))) (o p (o (o p p) (o p p))))))) (o (o (o p (o p p)) (o p (o (o p
  p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o (o p (o p p)) (o (o p p) (o p w3))) (o (o (o p p) (o p
  p)) (o (o p w3) (o p w3))))) (o (o (o p p) (o p (o p p))) (o (o (o (o p p) (o p p)) (o (o w3 w3) (o w3
  w3))) (o (o (o p p) (o p p)) (o (o w3 w3) (o w3 w3))))))))

theorem part212 : tree Four.pass direction 30 (L (R (L (R (L (L (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan212
  decide +kernel

private def plan213 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o w3 w3) (o w3 w3))) (o (o (o p w3) (o p w3)) (o (o w3 w3) (o w3
  w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))))) (o (o (o (o (o p w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o
  w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part213 : tree Four.pass direction 29 (L (R (R (L (R (L (L (L (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan213
  decide +kernel

private def plan214 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part214 : tree Four.pass direction 29 (R (R (R (L (R (L (L (L (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan214
  decide +kernel

private def plan215 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part215 : tree Four.pass direction 24 (L (L (L (L (L (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan215
  decide +kernel

private def plan216 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h2) h2) h2))))))

theorem part216 : tree Four.pass direction 24 (R (L (L (L (L (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan216
  decide +kernel

private def plan217 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o w3 (s 2 (i
  (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2)
  h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))))) (o (o (o w3
  w3) (o w3 w3)) (o (o w3 (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o w3 w3)))) (o (o (o (o (s 2 (i (i (i (i
  h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3)
  h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))))) (o (o (o
  (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o w3 (s 2 (i (i (i (i h5
  h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o
  (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))))))

theorem part217 : tree Four.pass direction 25 (R (L (L (L (L (L (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan217
  decide +kernel

private def plan218 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h3) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5
  h3) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h3) h2) h2) h2)) (s 2 (i (i (i (i h5 h3) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h3) h2) h2) h2)) (s 2
  (i (i (i (i h5 h3) h2) h2) h2))))))

theorem part218 : tree Four.pass direction 24 (L (L (R (L (L (L (L (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan218
  decide +kernel

end D4
end Segments.Subdivision
