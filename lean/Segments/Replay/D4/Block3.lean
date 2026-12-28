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

private def plan23 : Four.Guide :=
  (o (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 (o w2 w2)) (o (o w2 w2) (o w2 w2)))) (o (o (o w2 (o w2
  w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o (o w2 w2) (o w2 w2)))))) (o (o
  (o (o (o w2 w2) w3) (o (o w2 w2) (o (o w2 w2) (o w2 w2)))) (o (o w3 w3) (o w3 w3))) (o (o (o (o (o w2
  w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))) (o (o w3
  w3) (o (o (o w2 w2) (o w2 w2)) w3))))) (o (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o
  (o (o w2 (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))))) (o
  (o (o (o w2 w2) (o (o w2 w2) (o w2 w2))) (o (o w2 (o w2 w2)) (o (o w2 w2) (o w2 w2)))) (o (o (o (o w2
  w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))))) (o (o (o
  (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2
  w2)))) (o (o (o (o w2 w2) (o w2 w2)) w3) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))))) (o (o (o
  (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))))
  (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2
  w2))))))))

theorem part23 : tree Four.pass direction 28 (L (L (L (L (L (R (R (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan23
  decide +kernel

private def plan24 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o w3 (o w3 w3))))) (o (o (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o (o (o w2 w3) (o w2 w3)) w3)) (o (o w3
  w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3))))))

theorem part24 : tree Four.pass direction 28 (R (L (L (L (L (R (R (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan24
  decide +kernel

private def plan25 : Four.Guide :=
  (o (o (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2)
  (o w2 w2)))) (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2
  w2) (o w2 w2))))) (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2))
  (o (o w2 w2) (o w2 w2)))) (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2
  w2)) (o (o w2 w2) (o w2 w2)))))) (o (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o
  w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))) (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w3))) (o
  (o (o w2 w2) (o w2 w2)) (o (o w2 w3) (o w3 w3))))) (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2
  w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w3)))) (o (o (o (o w2 w3) (o w2 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part25 : tree Four.pass direction 27 (L (L (R (L (L (L (R (R (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan25
  decide +kernel

private def plan26 : Four.Guide :=
  (o (o (o (o (o (o (o w2 w2) (s 2 h4)) (o (o w2 w2) (o w2 w2))) (o (o (s 2 h4) (s 2 h4)) (o (o w2 w2) (o
  w2 w2)))) (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2
  w2) (o w2 w2))))) (o (o (o (o (s 2 h4) (s 2 h4)) (o (o w2 w2) (o w2 w2))) (o (o (s 2 h4) (s 2 h4)) (o
  (o w2 w2) (o w2 w2)))) (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 (s 2 h4)))) (o (o (o w2 w2) (o
  w2 w2)) (o (o w2 (s 2 h4)) (o (s 2 h4) (s 2 h4))))))) (o (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w3)
  (o (s 2 h4) (s 2 h4)))) (o (o (o w2 (s 2 h4)) (o w2 (s 2 h4))) (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s
  2 h4))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o (s 3 h4) w3)) (o (o
  w3 w3) (o w3 w3))))) (o (o (o (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (s 2 h4) (s 2 h4))
  (o (s 2 h4) (s 2 h4)))) (o (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (s 2 h4) (s 2 h4)) (o
  (s 2 h4) (s 2 h4))))) (o (o (o (o (s 3 h4) w3) (o (s 3 h4) (s 3 h4))) (o (o w3 w3) (o w3 w3))) (o (o (o
  (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o w3 w3) (o (s 3 h4) w3)))))))

theorem part26 : tree Four.pass direction 27 (R (L (R (L (L (L (R (R (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan26
  decide +kernel

private def plan27 : Four.Guide :=
  (o (o (o (o (o (o (o (o w3 w3) (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o
  (o w3 w3) (o w3 w3))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))) (o (o w3 w3) (o (o (o w3 w3) (o w3 w3)) w3)))) (o (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o
  (o (o (o w3 w3) (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (s 3 h4)))))) (o
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o (s 3 h4) w3)) (o (o w3 w3) (o w3
  w3))))))

theorem part27 : tree Four.pass direction 28 (R (R (L (L (L (R (R (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan27
  decide +kernel

private def plan28 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o (o (o w3 w3) (o w3 w3))
  w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 p) (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))))) (o (o (o (o (o (o (o w3 w3) (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))) (o (o w3 w3) (o w3 w3))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o w3 (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) w3))))
  (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))))))

theorem part28 : tree Four.pass direction 30 (R (L (L (R (R (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan28
  decide +kernel

private def plan29 : Four.Guide :=
  (o (o (o (o (o (o (s 2 h4) (s 2 h4)) (o (o w2 w2) (o w2 w2))) (o (o (s 2 h4) (s 2 h4)) (o (o w2 w2) (o
  w2 (s 2 h4))))) (o (o (o (o w2 (s 2 h4)) (o w2 (s 2 h4))) (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2
  h4)))) (o (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2
  h4)))))) (o (o (o (o (s 2 h4) (s 2 h4)) (o (o w2 (s 2 h4)) (s 3 h4))) (o (s 3 h4) (s 3 h4))) (o (o (o
  (o (s 2 h4) (s 2 h4)) (s 3 h4)) (o (o (s 2 h4) (s 2 h4)) (s 3 h4))) (o (s 3 h4) (s 3 h4))))) (o (o (o
  (o (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4)))) (o
  (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))))) (o (o
  (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) w3) (o (s 3 h4) (s 3 h4)))) (o (o (o (s
  3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (s 3 h4))))) (o (o (o (o (o (s 2 h4) (s
  2 h4)) (s 3 h4)) (o (o (s 2 h4) (s 2 h4)) (s 3 h4))) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (o
  (s 3 h4) (s 3 h4))))))

theorem part29 : tree Four.pass direction 27 (L (L (L (L (R (L (R (R (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan29
  decide +kernel

private def plan30 : Four.Guide :=
  (o (o (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3
  h4)))) (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3
  h4))))) (o (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3
  h4)))) (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3
  h4))))))

theorem part30 : tree Four.pass direction 27 (R (L (L (L (R (L (R (R (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan30
  decide +kernel

private def plan31 : Four.Guide :=
  (o (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (s 3 h4)) (s 3 h4)))
  (o (o (o (o w3 w3) (s 3 h4)) (s 3 h4)) (o (s 3 h4) (s 3 h4)))) (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4)
  (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))))) (o (o (o (o (s 3 h4) w3) (o (s 3 h4) (s 3
  h4))) (o (o w3 w3) (o w3 w3))) (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) w3) (o
  (s 3 h4) w3))))) (o (o (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (o
  (s 3 h4) (s 3 h4)))) (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (o (s
  3 h4) (s 3 h4))))) (o (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (o (s
  3 h4) (s 3 h4)))) (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (o (s 3
  h4) (s 3 h4)))))))

theorem part31 : tree Four.pass direction 28 (R (L (L (R (L (R (R (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan31
  decide +kernel

private def plan32 : Four.Guide :=
  (o (o (o (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i h4 h4)) (s 3 (i h4 h4)))) (o (o (s 3 h4) (s
  3 h4)) (o (s 3 (i h4 h4)) (s 3 (i h4 h4))))) (o (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i h4
  h4)) (s 3 (i h4 h4)))) (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i h4 h4)) (s 3 (i h4 h4)))))) (o
  (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 (i h4 h4)) (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3
  h4)))) (o (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i h4 h4)) (s 3 (i h4 h4)))) (o (o (s 3 (i h4
  h4)) (s 3 (i h4 h4))) (o (s 3 (i h4 h4)) (s 3 (i h4 h4)))))))

theorem part32 : tree Four.pass direction 27 (L (L (R (L (R (L (R (R (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan32
  decide +kernel

private def plan33 : Four.Guide :=
  (o (o (o (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4)))) (o
  (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i h4 h4)) (s 3 (i h4 h4))))) (o (o (o (s 3 (i (i h4 h4)
  h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4)))) (o (o (s 3 (i (i h4 h4)
  h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4)))))) (o (o (o (o (s 3 (i
  h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i h4 h4)) (s 3 (i h4 h4)))) (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o
  (s 3 (i h4 h4)) (s 3 (i h4 h4))))) (o (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i
  (i h4 h4) h4)) (s 3 (i (i h4 h4) h4)))) (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i h4 h4))) (o (s 3 (i (i h4
  h4) h4)) (s 3 (i (i h4 h4) h4)))))))

theorem part33 : tree Four.pass direction 27 (R (L (R (L (R (L (R (R (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan33
  decide +kernel

end D4
end Segments.Subdivision
