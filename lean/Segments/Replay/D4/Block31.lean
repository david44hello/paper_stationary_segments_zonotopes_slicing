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

private def plan333 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 (i h4 h4)) h4) h4))) (o (s 3 (i (i (i h5 (i
  h4 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 3 (i (i (i h5 (i h4 h4)) h4) h4)) (s 3
  (i (i (i h5 (i h4 h4)) h4) h4))) (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4))
  h4) h4))))) (o (o (o (s 3 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)) (s 3 (i (i (i h5 (i h5 h4)) (i h4 h4))
  h4))) (o (s 3 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i (i h4
  h4) h4)) h4)))) (o (o (s 3 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h4
  h4))) (i h4 h4)) h4))) (o (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i (i h4 h4) h4)) h4)) (s 3 (i (i (i h5 (i
  h5 (i h5 (i h5 h4)))) (i (i h4 h4) h4)) h4))))))

theorem part333 : tree Four.pass direction 26 (L (R (L (L (L (L (L (L (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan333
  decide +kernel

private def plan334 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i h4 h4)) h4) h4)) (s 3 (i (i (i h5 h5) h4) h4))) (o (s 3 (i (i (i h5 (i
  h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)))) (o (o (s 3 (i (i (i h5 h5) h4) h4)) (s 3
  (i (i (i h5 h5) h4) h4))) (o (s 3 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)) (s 3 (i (i (i h5 (i h5 h4)) (i
  h4 h4)) h4))))) (o (o (o (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i h4 h4)) h4)) (s 3 (i (i (i h5 (i h5 (i
  h5 h4))) (i h4 h4)) h4))) (o (s 3 (i (i (i h5 (i h5 (i h5 (i h5 h4)))) (i (i (i h4 h4) h4) h4)) h4)) (s
  3 (i (i (i h5 (i h5 (i h5 (i h5 (i h5 h4))))) (i (i (i h4 h4) h4) h4)) h4)))) (o (o (s 3 (i (i (i h5 (i
  h5 (i h5 h4))) (i (i h4 h4) h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i (i h4 h4) h4)) h4))) (o (s
  3 (i (i (i h5 (i h5 (i h5 (i h5 (i h5 (i h5 h4)))))) (i (i (i (i h4 h4) h4) h4) h4)) h4)) (o (s 3 (i (i
  (i h5 (i h4 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4)))))))

theorem part334 : tree Four.pass direction 26 (R (R (L (L (L (L (L (L (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan334
  decide +kernel

private def plan335 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5
  h4) h4)))) (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5
  h4) h4))))) (o (o (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s
  3 (i (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h4) h4))) (o (s 3 (i (i (i h5
  h4) h4) h4)) (s 3 (i (i h5 h4) h4)))))) (o (o (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o
  (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h4) h4)))) (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o
  (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h4) h4))))) (o (o (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h4)
  h4))) (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h4) h4)))) (o (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h4)
  h4))) (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h3) h4)))))))

theorem part335 : tree Four.pass direction 27 (L (R (L (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan335
  decide +kernel

private def plan336 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 h5) h4) h4)) (s 3 (i (i (i h5 h5) h4) h4))) (o (s 3 (i (i (i h5 (i h5 h5))
  (i h4 h4)) h4)) (s 3 (i (i (i h5 (i h5 h5)) (i h4 h4)) h4)))) (o (o (s 3 (i (i (i h5 h5) (i h4 h4))
  h4)) (s 3 (i (i (i h5 h5) (i h4 h4)) h4))) (o (s 3 (i (i (i h5 (i h5 h5)) (i h4 h4)) h4)) (s 3 (i (i (i
  h5 h5) (i (i h4 h4) h4)) h4))))) (o (o (o (s 3 (i (i (i h5 (i h5 (i h5 h5))) (i (i h4 h4) h4)) h4)) (s
  3 (i (i (i h5 (i h5 (i h5 h5))) (i (i (i h4 h4) h4) h4)) h4))) (o (o (s 3 (i (i (i h5 h5) h4) h4)) (s 3
  (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 3 (i (i (i h5 h5) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4)
  h4))))) (o (o (s 3 (i (i (i h5 (i h5 h5)) (i (i (i (i h4 h4) h4) h4) h4)) h4)) (s 3 (i (i (i h5 (i h5
  h5)) (i (i (i (i (i h5 (i (i (i h5 h4) h4) h4)) (i h4 h4)) h4) h4) h4)) h3))) (o (o (s 3 (i (i (i h5
  h5) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4))) (o (s 3 (i (i (i h5 h5) h4) h4)) (s 3 (i (i
  (i h5 (i h5 h4)) (i h4 h4)) h4)))))))

theorem part336 : tree Four.pass direction 26 (L (R (R (L (L (L (L (L (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan336
  decide +kernel

private def plan337 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 h5) (i h4 h4)) h4)) (s 3 (i (i (i h5 h5) (i h4 h4)) h4))) (o (s 3 (i (i (i
  h5 h5) (i (i h4 h4) h4)) h4)) (s 3 (i (i (i h5 h5) (i (i (i h4 h4) h4) h4)) h3)))) (o (o (s 3 (i (i (i
  h5 h5) h3) h4)) (s 3 (i (i (i h5 h5) h3) h3))) (o (s 3 (i (i (i h5 h5) h3) h3)) (s 3 (i (i (i h5 h5)
  h3) h3))))) (o (o (o (o (s 3 (i (i (i h5 h5) h4) h4)) (s 3 (i (i (i h5 h5) h4) h4))) (s 3 (i (i (i h5
  (i h5 h5)) (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h4)) h3))) (o (o (s 3 (i (i (i h5 h5) h4)
  h4)) (s 3 (i (i (i h5 (i h5 h5)) (i h4 h4)) h4))) (o (s 3 (i (i (i h5 h5) (i h4 h4)) h4)) (s 3 (i (i (i
  h5 (i h5 h5)) (i h4 h4)) h4))))) (o (o (s 3 (i (i (i h5 (i h5 h5)) h3) h3)) (s 3 (i (i (i h5 (i h5 h5))
  h3) h3))) (o (s 3 (i (i (i h5 (i h5 (i h5 (i h5 (i h5 h3))))) h3) h3)) (s 3 (i (i (i h5 (i h5 (i h5 (i
  h5 h3)))) h3) h3))))))

theorem part337 : tree Four.pass direction 26 (R (R (R (L (L (L (L (L (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan337
  decide +kernel

private def plan338 : Four.Guide :=
  (o (o (o (s 3 (i (i (i h5 (i h5 (i h5 (i h4 h4)))) (i (i h4 h4) h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5
  (i (i h5 h4) h4)))) (i (i (i h4 h4) h4) h4)) h4))) (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i
  (i (i h5 (i h5 h4)) (i h4 h4)) h4))) (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5
  h4)) (i h4 h4)) h4))))) (o (o (s 3 (i (i (i h5 (i h5 (i h5 (i (i h5 h5) (i (i (i h5 h4) h4) h4))))) (i
  (i (i (i h4 h4) h4) h4) h4)) h4)) (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4))
  h4) h4)))) (o (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4))) (o
  (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4))))))

theorem part338 : tree Four.pass direction 25 (L (L (L (L (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan338
  decide +kernel

private def plan339 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4))
  h4))) (o (s 3 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4))
  h4)))) (o (o (s 2 (i (i (i h5 (i h5 (i h5 h4))) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 (i h5 h4))) (i
  (i h4 h4) h4)) h4))) (o (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i (i h4 h4) h4)) h4)) (s 3 (i (i (i h5 (i
  h5 (i h5 (i h4 h4)))) (i (i h4 h4) h4)) h4))))) (o (o (o (s 3 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4))
  h4)) (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i h4 h4)) h4))) (o (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i h4
  h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 (i h4 h4)))) (i (i h4 h4) h4)) h4)))) (o (o (s 3 (i (i (i h5 (i
  h5 (i h5 (i h4 h4)))) (i (i h4 h4) h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 (i (i h5 h4) h4)))) (i (i (i
  h4 h4) h4) h4)) h4))) (o (s 3 (i (i (i h5 (i h5 (i h5 (i (i h5 h4) h4)))) (i (i h4 h4) h4)) h4)) (o (s
  2 (i (i h4 h4) h4)) (s 2 (i (i h4 h4) h4)))))))

theorem part339 : tree Four.pass direction 25 (R (L (L (L (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan339
  decide +kernel

private def plan340 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 3 (i (i (i
  h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 3 (i (i (i h5 (i h5 h4)) (i h4
  h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i h4 h4)) h4))) (o (s 3 (i (i (i h5 (i h5 (i h4 h4))) (i
  h4 h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i h4 h4)) h4))))) (o (o (o (s 3 (i (i (i h5 (i h5 h4))
  h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4))) (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i
  (i (i h5 (i h5 h4)) (i h4 h4)) h4)))) (o (o (s 3 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4)) (s 3 (i
  (i (i h5 (i h5 (i h5 h4))) (i h4 h4)) h4))) (o (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i h4 h4)) h4)) (s 3
  (i (i (i h5 (i h5 (i h5 h4))) (i (i h4 h4) h4)) h4))))))

theorem part340 : tree Four.pass direction 25 (L (R (L (L (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan340
  decide +kernel

private def plan341 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i h4 h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 (i (i h5
  h4) h4)))) (i (i h4 h4) h4)) h4))) (o (s 3 (i (i (i h5 (i h5 (i h5 h4))) (i (i h4 h4) h4)) h4)) (s 3 (i
  (i (i h5 (i h5 (i h5 (i h5 h4)))) (i (i h4 h4) h4)) h4)))) (o (o (o (s 2 (i (i h4 h4) h4)) (s 2 (i (i
  h4 h4) h4))) (o (s 2 (i (i h4 h4) h4)) (s 2 (i (i h4 h4) h4)))) (o (o (s 2 (i (i h4 h4) h4)) (s 2 (i (i
  h4 h4) h4))) (o (s 2 (i (i h4 h4) h4)) (s 2 (i (i h4 h4) h4)))))) (o (o (o (s 3 (i (i (i h5 (i h5 (i h5
  (i h5 h4)))) (i (i h4 h4) h4)) h4)) (s 3 (i (i (i h5 (i h5 (i h5 (i h5 (i (i h5 h4) h4))))) (i (i (i h4
  h4) h4) h4)) h4))) (o (s 3 (i (i (i h5 (i h5 (i h5 (i h5 h4)))) (i (i h4 h4) h4)) h4)) (o (s 3 (i (i h4
  h4) h4)) (s 3 (i (i h4 h4) h4))))) (o (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i
  (i (i h4 h4) h4) h4)) (s 3 (i (i (i h4 h4) h4) h4)))) (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4)
  h4))) (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3 (i (i (i h4 h4) h4) h4)))))))

theorem part341 : tree Four.pass direction 25 (R (R (L (L (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan341
  decide +kernel

private def plan342 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h5 (i h5 (i h4 h4)))) (i (i h4 h4) h4)) h4)) (o (s 2 (i (i h4 h4) h4))
  (s 2 (i (i h4 h4) h4)))) (o (s 3 (i (i (i h5 (i h5 (i h5 (i (i (i h5 (i h5 h4)) h4) h4)))) (i (i (i h4
  h4) h4) h4)) h4)) (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4))))) (o (o (o (s 2 (i (i
  (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4))) (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4)
  h4) h4)))) (o (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4))) (o (s 2 (i (i (i h4 h4)
  h4) h4)) (s 2 (i (i (i h4 h4) h4) h4)))))) (o (o (o (o (s 2 (i (i h4 h4) h4)) (s 2 (i (i h4 h4) h4)))
  (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4)))) (o (o (s 2 (i (i (i h4 h4) h4) h4)) (s
  2 (i (i (i h4 h4) h4) h4))) (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4))))) (o (o (o
  (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4))) (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i
  (i (i h4 h4) h4) h4)))) (o (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4))) (o (s 2 (i
  (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))))))

theorem part342 : tree Four.pass direction 25 (L (L (R (L (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan342
  decide +kernel

end D4
end Segments.Subdivision
