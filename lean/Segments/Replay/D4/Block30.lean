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

private def plan321 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3) h3) h3) h2))
  (o (s 2 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i (i h5 (i h5 h5))
  h3) h3) h3) h3) h3) h2)))) (o (s 2 (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3) h2)) (o (s 2
  (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3))
  h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h2))) (o (o w3
  w3) (o w3 w3))) (o (o (s 2 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i
  (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h2))) (o (o w3 w3) (o w3 w3)))))

theorem part321 : tree Four.pass direction 25 (L (L (L (R (L (L (R (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan321
  decide +kernel

private def plan322 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i (i (i
  (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3) h3) h2))) (o w3 w3)) (o (o (o (s 2 (i (i (i (i (i (i (i h5 h3)
  h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3) h2))) (o (s 2 (i
  (i (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) h3) h3) h3) h3) h3) h3) h2)) (s 2 (i (i (i (i (i (i (i
  (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3) h3) h2)))) (o (o (s 2 (i (i (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3) h3) h2)) w3) (o (s 2 (i (i (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3)
  h3) h2)) w3))))

theorem part322 : tree Four.pass direction 25 (R (L (L (R (L (L (R (R (R (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan322
  decide +kernel

private def plan323 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))))))

theorem part323 : tree Four.pass direction 26 (R (L (R (L (L (R (R (R (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan323
  decide +kernel

private def plan324 : Four.Guide :=
  (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))) (o (o (o (o w3 (o (o w3 w3) w3)) (o w3 w3)) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o w3 (o (o w3 w3) w3)))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part324 : tree Four.pass direction 27 (R (R (L (L (R (R (R (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan324
  decide +kernel

private def plan325 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part325 : tree Four.pass direction 29 (R (L (R (R (R (L (L (L (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan325
  decide +kernel

private def plan326 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part326 : tree Four.pass direction 27 (L (L (L (R (R (R (R (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan326
  decide +kernel

private def plan327 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o w3 (o w3 w3)) (o w3 w3)) (o (o (o (o w3 w3) w3) (o (o w3 w3) (o w3 w3))) (o
  w3 w3)))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o
  w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3)
  w3) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o
  w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part327 : tree Four.pass direction 27 (R (L (L (R (R (R (R (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan327
  decide +kernel

private def plan328 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o (o (o w3 w3) w3) (o (o w3 w3) (o w3 w3))) (o w3
  w3)) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o w3 w3) (o (o w3 w3) w3)))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part328 : tree Four.pass direction 27 (L (R (L (R (R (R (R (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan328
  decide +kernel

private def plan329 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part329 : tree Four.pass direction 27 (R (R (L (R (R (R (R (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan329
  decide +kernel

private def plan330 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o (o (o w3 w3) w3) (o (o w3 w3) (o w3 w3))) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part330 : tree Four.pass direction 28 (L (R (R (R (R (R (L (L (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan330
  decide +kernel

private def plan331 : Four.Guide :=
  (o (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o w3 w3) (o (o w3 w3) w3))) (o
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 (o (o w3 w3) w3)) (o w3 w3)))) (o (o (o (o (o (o w3 w3) (o
  w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o w3 (o (o w3 w3) w3))) (o (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))) (o (o (o (o (o w3 w3)
  (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3
  w3) (o w3 w3)) (o (o w3 (o (o w3 w3) w3)) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))))))

theorem part331 : tree Four.pass direction 28 (R (R (R (R (R (R (L (L (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan331
  decide +kernel

private def plan332 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h4) h4))) (o (s 3 (i (i (i h4 h4) h4) h4)) (s 3 (i
  (i (i h4 h4) h4) h4)))) (o (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h4) h4))) (o (s 3 (i (i (i h4 h4)
  h4) h4)) (s 3 (i (i (i h4 h4) h4) h4))))) (o (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4)
  h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h5 h4)
  h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4)
  h4)))))) (o (o (o (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h4) h4))) (o (s 3 (i (i h5 h4) h4)) (s 3 (i
  (i h5 h4) h4)))) (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i (i h5 h4) h4)) (s 3 (i
  (i h5 h4) h4))))) (o (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i
  (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i h5
  h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))))))

theorem part332 : tree Four.pass direction 27 (L (L (L (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan332
  decide +kernel

end D4
end Segments.Subdivision
