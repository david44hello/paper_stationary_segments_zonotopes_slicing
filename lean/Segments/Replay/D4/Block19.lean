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

private def plan196 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o
  (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5
  (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3)
  h4)) (s 2 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h4))))))

theorem part196 : tree Four.pass direction 24 (R (R (R (R (R (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan196
  decide +kernel

private def plan197 : Four.Guide :=
  (o (o (o (o p p) (o p p)) (o (o p p) (o p (o p p)))) (o (o (o p p) (o p p)) (o (o p (o (o p p) (o p
  p))) (o p (o (o p p) (o p p))))))

theorem part197 : tree Four.pass direction 30 (L (L (L (R (L (L (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan197
  decide +kernel

private def plan198 : Four.Guide :=
  (o (o (o p p) (o p p)) (o (o (o (o p p) (o p p)) (o (o p (o (o p p) (o p p))) (o p (o (o p p) (o p
  w3))))) (o (o (o p p) (o p p)) (o (o (o (o p p) (o p p)) (o (o p w3) (o p w3))) (o (o (o p p) (o p p))
  (o (o w3 w3) (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h2) h2))))))))

theorem part198 : tree Four.pass direction 27 (L (L (L (R (L (L (R (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan198
  decide +kernel

private def plan199 : Four.Guide :=
  (o (o (o p (o p p)) (o p (o (o p p) (o p p)))) (o (o (o (o p p) (o p (o p (s 2 (i (i (i (i (i (i h5 (i
  h5 h5)) h3) h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i (i h5 (i (i (i h5 (i h5 h5)) h3) h3)) h3) h3)
  h2) h2)) (s 2 (i (i (i (i (i h5 (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h2) h2))) (o (s 2 (i (i (i (i
  (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3)
  h2) h2)))) (o (o (s 2 (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h2) h2)) (s 2 (i (i (i
  (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h2) h2))) (s 2 (i (i (i (i (i (i h5 h5) (i (i (i h5 (i
  (i (i h5 h3) h3) h3)) h3) h3)) h3) h3) h2) h2))))) (o (o (o p (o (s 2 (i (i (i (i (i (i h5 (i h5 (i h5
  h5))) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h2) h2)))) (o p (s 2
  (i (i (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3) h2) h2)))) (o (o (s 2 (i (i (i
  (i (i (i h5 (i h5 (i h5 (i h5 (i h5 h3))))) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 (i h5 h5))
  h3) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h2) h2)) (s 2 (i (i (i
  (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h2) h2)))))))

theorem part199 : tree Four.pass direction 27 (R (L (L (R (L (L (R (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan199
  decide +kernel

private def plan200 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h5)) (i (i (i (i (i h5 h3) h3) h3) h3) h3))) h3) h3)
  h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h2) h2))) (o (s 2 (i (i (i (i
  (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 h5) h3))
  h3) h3) h2) h2))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (s 2 (i (i (i (i (i h5
  (i h5 (i (i h5 h3) h3))) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i h5 (i (i (i h5 h5) h3) h3))) h3)
  h3) h2) h2))) (o (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 (i h5 (i (i h5 h3) h3))) h3))) h3) h3) h2) h2))
  (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h2) h2)))))))

theorem part200 : tree Four.pass direction 26 (L (L (R (L (R (L (L (R (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan200
  decide +kernel

private def plan201 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o w3 (s 2 (i
  (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2)
  h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))))) (o (o (o w3
  w3) (o w3 w3)) (o (o w3 (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o w3 w3)))) (o (o (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2)
  h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))))) (o (o (o
  (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o w3 (s 2 (i (i (i (i h5
  h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o
  (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))))))

theorem part201 : tree Four.pass direction 25 (L (R (L (R (L (R (L (L (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan201
  decide +kernel

private def plan202 : Four.Guide :=
  (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (s 2 (i (i (i (i (i h5 (i h5
  (i (i h5 (i h5 h3)) h3))) h3) h3) h2) h2))) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))))

theorem part202 : tree Four.pass direction 25 (R (R (L (R (L (R (L (L (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan202
  decide +kernel

private def plan203 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i
  (i h5 (i h5 h3)) h3)) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h2)
  h2)) (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h2) h2)))) (o (s 2 (i (i (i (i (i h5 (i (i
  (i h5 (i h5 h3)) h3) h3)) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h2) h2))))
  (o (o (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 h5) h3))
  h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h2) h2)) (s 2 (i (i (i (i
  (i h5 (i h5 h3)) h3) h3) h2) h2)))) (o (s 2 (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3)
  h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h2) h2)))))

theorem part203 : tree Four.pass direction 25 (L (L (R (R (L (R (L (L (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan203
  decide +kernel

private def plan204 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5
  (i (i (i h5 h3) h3) h3)) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h2) h2)) (s 2
  (i (i (i (i (i (i h5 h5) h3) h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3)
  h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i h5 h3) h3)
  h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h2) h2)))))

theorem part204 : tree Four.pass direction 25 (R (L (R (R (L (R (L (L (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan204
  decide +kernel

private def plan205 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i
  h5 (i (i h5 h3) h3))) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 (i h5 h3)) h3))) h3)
  h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h2) h2)))) (o (s 2 (i (i (i (i (i
  h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h2) h2)) (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h2)
  h2)) (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h2) h2))))) (o (o (o (o w3 w3) (s 2 (i (i (i (i (i h5 (i
  h5 (i (i h5 (i h5 h3)) h3))) h3) h3) h2) h2))) (o (o w3 w3) (o w3 w3))) (o (o (s 2 (i (i (i (i (i h5 (i
  h5 (i (i h5 h3) h3))) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h2) h2))) (o (s 2 (i
  (i (i (i (i h5 (i h5 (i (i h5 (i (i h5 h3) h3)) h3))) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i h5 (i
  (i h5 h3) h3))) h3) h3) h2) h2))))))

theorem part205 : tree Four.pass direction 25 (L (R (R (R (L (R (L (L (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan205
  decide +kernel

private def plan206 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i (i
  h5 (i h5 h3)) h3)) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h2) h2)) (s 2
  (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i (i h5 (i (i h5 (i h5 (i
  (i h5 h5) h3))) h3)) h3) h3) h2) h2)) (o (s 2 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h2) h2)) (s 2 (i (i
  (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h2) h2)))) (o (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3)
  h2) h2)) (s 2 (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h2) h2)))))

theorem part206 : tree Four.pass direction 25 (R (R (R (R (L (R (L (L (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan206
  decide +kernel

private def plan207 : Four.Guide :=
  (o (o (o p (o (o p p) (o p p))) (o (o p p) (o (o p p) (o p (s 2 (i (i (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h3) h2) h2)))))) (o (o (o (o (s 2 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i (i h5 (i
  h5 h5)) h3)) h3) h3)) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h2)
  h2))) (o (s 2 (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 h3)
  h3) h3) h3) h2) h2)))) (o (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i
  (i (i h5 (i h5 h3)) h3) h3) h3) h2) h2))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2)) (s 2 (i
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h2) h2))))) (o (o (o (s 2 (i (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2) h2))) (o (s 2 (i (i (i (i
  (i (i (i h5 h3) h3) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h2) h2)))) (o
  (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2)
  h2))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h2) h2)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3)
  h2) h2)))))))

theorem part207 : tree Four.pass direction 27 (L (L (R (R (L (L (R (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan207
  decide +kernel

end D4
end Segments.Subdivision
