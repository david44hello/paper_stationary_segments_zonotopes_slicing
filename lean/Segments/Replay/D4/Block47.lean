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

private def plan502 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (s 3 (i (i (i (i (i h5 h3) h3)
  h3) h3) h3)) w3) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3)
  h3) h3))) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3) h3)))) (o (o w3 w3) (o (s
  3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) w3))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (s 3 (i (i (i
  (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))) (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3)
  h3) h3) h3) h3))) w3) (o (o (o w3 w3) (o w3 w3)) (o (s 3 (i (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3)
  h3) h3) h3)) (o w3 w3)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o
  w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part502 : tree Four.pass direction 28 (L (L (L (R (R (L (R (L (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan502
  decide +kernel

private def plan503 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o w3 (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o w3 w3)))) (o (o (o (o (o w3 w3) (o
  w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part503 : tree Four.pass direction 28 (R (L (L (R (R (L (R (L (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan503
  decide +kernel

private def plan504 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o w3 (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) w3)) (o (o
  w3 w3) (o w3 w3))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o w3 w3) (o (o (o w3 w3) (o w3 w3)) w3)))))

theorem part504 : tree Four.pass direction 27 (L (L (R (L (R (R (L (R (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan504
  decide +kernel

private def plan505 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o w3 (o w3 w3))) (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part505 : tree Four.pass direction 27 (R (L (R (L (R (R (L (R (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan505
  decide +kernel

private def plan506 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o (o w3 (o w3 w3)) w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (o
  (o w3 w3) (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o w3 w3) (o w3 w3))))
  (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))))))

theorem part506 : tree Four.pass direction 28 (R (R (L (R (R (L (R (L (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan506
  decide +kernel

private def plan507 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o (o (o w3 w3) (o w3 w3))
  w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3)
  (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o w3 w3) (o (o (o w3 w3) (o w3 w3)) w3))) (o
  (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o (o (o w3 w3)
  (o w3 w3)) (o w3 (o w3 w3)))) (o (o w3 w3) (o w3 w3))))))

theorem part507 : tree Four.pass direction 30 (R (R (R (L (R (L (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan507
  decide +kernel

private def plan508 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i
  h5 h3)) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h4)) (s 2 (i (i (i
  (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3))
  h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5
  (i (i h5 (i h5 h3)) h3)) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 (i h5 h3)) h3)) h3))
  h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h4)) (s 2 (i (i (i
  (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h5) h3)
  h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h5)) h3) h3)) h3) h3) h3)))) (o (o (s 2
  (i (i (i (i h5 (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3)) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h5) (i
  (i (i h5 (i h5 h5)) (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) h3) h3) h3)) h3)) h3) h3) h3))) (o (s 2 (i
  (i (i (i (i h5 h5) (i (i (i h5 (i h5 (i h5 (i h5 (i (i h5 h3) h3))))) h3) h3)) h3) h3) h3)) (o (s 2 (i
  (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3)
  h4)))))))

theorem part508 : tree Four.pass direction 24 (L (L (L (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan508
  decide +kernel

private def plan509 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h3)) (s 2 (i (i (i (i h5 (i (i h5
  (i (i h5 (i h5 (i h5 h5))) h3)) h3)) h3) h3) h3))) (o (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 (i (i h5
  h3) h3)) h3)) h3)) h3) h3) h3)) (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h4)) (s 2 (i (i
  (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3))
  h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5
  (i h5 h3)) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3)))) (o (o (s 2 (i
  (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3))
  h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h3)) (s 2 (i (i (i (i h5
  (i (i h5 (i (i h5 (i h5 h3)) h3)) h3)) h3) h3) h3))))))

theorem part509 : tree Four.pass direction 23 (L (R (L (L (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan509
  decide +kernel

private def plan510 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i (i h5
  (i (i h5 h3) h3)) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3)
  h4)) (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i (i
  h5 h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h5) h3) h3)) h3) h3) h4))) (o (s 2 (i
  (i (i (i (i h5 h5) (i (i (i h5 h5) h3) h3)) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5
  h5)) h3) h3)) h3) h3) h3)))))

theorem part510 : tree Four.pass direction 22 (L (R (R (L (L (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan510
  decide +kernel

private def plan511 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3)) (s 2 (i (i (i (i h5 (i (i (i
  h5 h5) (i (i (i h5 h5) h3) h3)) h3)) h3) h3) h3))) (o (s 2 (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3))
  h3)) h3) h3) h3)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3)) h3) h3)
  h3)))) (o (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h5) h3) h3) h3)) h3)) h3)
  h3) h3)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 (i h5 (i h5 h3)))) h3) h3)) h3) h3) h3))) (o (s 2
  (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h5 h3) h3) h3) h3) h3)) h3)) h3) h3)
  h3)) (o (s 2 (i (i (i (i h5 h3) h3) h3) h4)) (s 2 (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part511 : tree Four.pass direction 22 (R (R (R (L (L (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan511
  decide +kernel

private def plan512 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5
  h5) (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3)) h3) h3) h3))) (o (s 2 (i (i (i (i (i h5
  h5) (i (i (i (i h5 h5) (i (i (i h5 h5) h3) h3)) h3) h3)) h3) h3) h3)) (o (s 2 (i (i (i (i (i h5 h5) (i
  (i (i h5 (i h5 h5)) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3)
  h4))))) (o (o (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 h5) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i
  h5 h5) (i (i (i h5 (i h5 h5)) h3) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5
  h5)) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h4)))) (o
  (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5)
  (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3)
  h3)) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h5) (i (i (i h5 (i (i h5 h3) h3)) h3) h3)) h3) h3) h3))))))

theorem part512 : tree Four.pass direction 23 (L (L (R (L (L (L (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan512
  decide +kernel

end D4
end Segments.Subdivision
