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

private def plan92 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i (i h5 h5) h4)) (i h4 h2)) h2)) (s 2 (i (i (i h5 (i (i h5 h5) (i h4
  h4))) (i h4 h2)) h2))) (o (s 2 (i (i (i h5 (i (i h5 h5) h4)) (i h4 h4)) h2)) (s 2 (i (i (i h5 (i (i h5
  h5) (i h4 h4))) (i h4 h4)) h2)))) (o (o (s 2 (i (i (i h5 (i (i h5 (i h5 h5)) (i (i h4 h4) h4))) (i h4
  h2)) h2)) (s 2 (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h4 h4) h4) h4) h4) h4))) (i h4
  h2)) h2))) (o (s 2 (i (i (i h5 (i (i h5 h5) (i (i h4 h4) h4))) (i h4 h4)) h2)) (s 2 (i (i (i h5 (i (i
  h5 (i h5 h5)) (i (i (i (i h4 h4) h4) h4) h4))) (i h4 h4)) h2))))) (o (o (o (s 2 (i (i (i h5 (i h5 h4))
  (i h4 h4)) h2)) (s 2 (i (i (i h5 (i (i h5 h5) (i h4 h4))) (i h4 h4)) h2))) (o (s 2 (i (i (i h5 (i h5
  h4)) (i h4 h4)) h2)) (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h2)))) (o (o (s 2 (i (i (i h5 (i (i
  h5 h5) (i (i h4 h4) h4))) (i h4 h4)) h2)) (s 2 (i (i (i h5 (i (i h5 h5) (i (i (i h5 h4) h4) h4))) (i h4
  h4)) h2))) (o (s 2 (i (i (i h5 (i (i h5 h5) (i (i h4 h4) h4))) (i h4 h4)) h2)) (s 2 (i (i (i h5 (i (i
  h5 h5) (i (i (i h5 h4) h4) h4))) (i h4 h4)) h2))))))

theorem part92 : tree Four.pass direction 25 (L (R (R (L (R (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan92
  decide +kernel

private def plan93 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))) (o (s 2 (i (i (i h4 h4) h2)
  h2)) (s 2 (i (i (i h4 h4) h2) h2)))) (o (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2)))
  (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))))) (o (o (o (s 2 (i (i (i h4 h4) h2)
  h2)) (s 2 (i (i (i h4 h4) h2) h2))) (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2)))) (o
  (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2
  (i (i (i h5 h4) h2) h2)))))) (o (o (o (s 2 (i (i (i h5 (i (i h5 (i h5 h5)) (i (i (i (i h5 (i h5 (i h5
  h5))) (i (i (i (i (i h5 h4) h4) h4) h4) h4)) h4) h4))) (i h4 h4)) h2)) (o (s 2 (i (i (i h4 h4) h2) h2))
  (s 2 (i (i (i h4 h4) h2) h2)))) (o (s 2 (i (i (i h5 (i (i h5 h5) (i (i (i h5 (i (i h5 (i h5 h4)) h4))
  h4) h4))) (i h4 h4)) h2)) (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))))) (o (o (o (s
  2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i
  (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h4) h2))) (o (s 2 (i (i
  (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h4) h2)))))))

theorem part93 : tree Four.pass direction 25 (R (R (R (L (R (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan93
  decide +kernel

private def plan94 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4))
  h4))) (o (s 2 (i (i (i h5 (i h5 (i (i h5 h4) h4))) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 (i (i h5 h4)
  h4))) (i h4 h4)) h4)))) (o (o (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5
  (i h4 h4))) (i h4 h4)) h4))) (o (s 2 (i (i (i h5 (i h5 (i (i h5 h4) h4))) (i h4 h4)) h4)) (s 2 (i (i (i
  h5 (i h5 (i (i h5 h4) h4))) (i (i h4 h4) h4)) h4))))) (o (o (o (s 2 (i (i (i h5 (i h5 (i (i h5 (i (i h5
  (i h5 h4)) h4)) (i h4 h4)))) (i (i h4 h4) h4)) h4)) (s 2 (i (i (i h5 (i h5 (i (i h5 (i h5 (i h4 h4)))
  (i h4 h4)))) (i (i h4 h4) h4)) h4))) (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h2)) (s 2 (i (i (i h5 (i h5
  h4)) h4) h2))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)))))
  (o (o (s 2 (i (i (i h5 (i h5 (i (i h5 (i h5 (i (i h5 h5) (i h4 h4)))) (i (i h4 h4) h4)))) (i (i h4 h4)
  h4)) h4)) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 2 (i
  (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4))) (o (s 2 (i (i (i h5 (i h5
  h4)) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)))))))

theorem part94 : tree Four.pass direction 26 (L (L (R (R (R (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan94
  decide +kernel

private def plan95 : Four.Guide :=
  (o (o (o (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 (i h5 h4))) (i h4
  h4)) h4))) (o (s 2 (i (i (i h5 (i h5 (i h5 h4))) (i (i h4 h4) h4)) h4)) (s 2 (i (i (i h5 (i h5 (i h5 (i
  h4 h4)))) (i (i h4 h4) h4)) h4)))) (o (o (s 2 (i (i (i h5 (i h5 (i h5 h4))) (i (i h4 h4) h4)) h4)) (s 2
  (i (i (i h5 (i h5 (i h5 h4))) (i (i h4 h4) h4)) h4))) (o (s 2 (i (i (i h5 (i h5 (i h5 (i (i h4 h4)
  h4)))) (i (i h4 h4) h4)) h4)) (s 2 (i (i (i h5 (i h5 (i h5 (i (i h5 (i (i h4 h4) h4)) h4)))) (i (i (i
  h4 h4) h4) h4)) h4)))))

theorem part95 : tree Four.pass direction 25 (L (R (L (R (R (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan95
  decide +kernel

private def plan96 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i
  h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)))) (o (o (s 2 (i (i (i h5 (i h5 h4))
  (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4))) (o (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4))
  h4)) (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4))))) (o (o (o (s 2 (i (i (i h5 (i h5 h4)) (i h4
  h4)) h4)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4))) (o (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4))
  (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)))) (o (o (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)) (s 2 (i
  (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4))) (o (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4)) (s 2
  (i (i (i h5 (i h5 (i h5 h4))) (i h4 h4)) h4))))))

theorem part96 : tree Four.pass direction 25 (R (R (L (R (R (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan96
  decide +kernel

private def plan97 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h2)) (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4))
  h2))) (o (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4))
  h4)))) (o (o (s 2 (i (i (i h5 (i h5 (i (i h4 h4) h4))) (i h4 h4)) h2)) (s 2 (i (i (i h5 (i (i h5 h5) (i
  (i (i h5 h4) h4) h4))) (i h4 h4)) h2))) (o (s 2 (i (i (i h5 (i h5 (i (i h4 h4) h4))) (i h4 h4)) h4)) (s
  2 (i (i (i h5 (i h5 (i (i h5 h4) h4))) (i h4 h4)) h4))))) (o (o (o (s 2 (i (i (i h5 (i h5 h4)) (i h4
  h4)) h4)) (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4))) (o (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i
  h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 (i (i h4 h4) h4))) (i h4 h4)) h4)))) (o (o (s 2 (i (i (i h5 (i h5
  (i (i h5 h4) h4))) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 (i (i h5 h4) h4))) (i h4 h4)) h4))) (o (s 2
  (i (i (i h5 (i h5 (i (i h5 h4) h4))) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 (i (i h5 (i (i h5 h4) h4))
  h4))) (i (i h4 h4) h4)) h4))))))

theorem part97 : tree Four.pass direction 25 (L (L (R (R (R (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan97
  decide +kernel

private def plan98 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i (i h5 h5) (i (i (i h5 (i h5 (i (i h5 h4) h4))) (i h4 h4)) h4))) (i h4
  h4)) h4)) (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2)))) (o (s 2 (i (i (i h5 (i (i h5
  h5) (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h5 h4) h4) h4) h4) h4)) h4))) (i (i h4 h4) h4)) h4))
  (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2))))) (o (o (o (s 2 (i (i (i h4 h4) h4)
  h2)) (s 2 (i (i (i h4 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o
  (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2
  (i (i (i h5 h4) h4) h2)))))) (o (o (o (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2)))
  (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2)))) (o (o (s 2 (i (i (i h4 h4) h4) h2)) (s
  2 (i (i (i h4 h4) h4) h2))) (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2))))) (o (o (o
  (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i
  (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2))) (o (s 2 (i
  (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))))))

theorem part98 : tree Four.pass direction 25 (R (L (R (R (R (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan98
  decide +kernel

private def plan99 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 (i (i h5 h4)
  h4))) (i h4 h4)) h4))) (o (s 2 (i (i (i h5 (i h5 (i (i h4 h4) h4))) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i
  h5 (i (i h5 h4) h4))) (i h4 h4)) h4)))) (o (o (s 2 (i (i (i h5 (i h5 (i (i h5 (i h4 h4)) h4))) (i (i h4
  h4) h4)) h4)) (s 2 (i (i (i h5 (i h5 (i (i h5 (i (i h5 h5) (i (i h4 h4) h4))) (i h4 h4)))) (i (i h4 h4)
  h4)) h4))) (o (s 2 (i (i (i h5 (i h5 (i (i h5 (i h5 h4)) h4))) (i (i h4 h4) h4)) h4)) (o (s 2 (i (i (i
  h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2)))))) (o (o (o (s 2 (i (i (i h5 (i h5 (i (i h5 h4) h4))) (i
  h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 (i (i h5 (i h5 h4)) h4))) (i (i h4 h4) h4)) h4))) (o (s 2 (i (i (i
  h5 (i h5 (i h5 h4))) (i (i h4 h4) h4)) h4)) (s 2 (i (i (i h5 (i h5 (i (i h5 (i h5 h5)) (i h4 h4)))) (i
  (i h4 h4) h4)) h4)))) (o (o (s 2 (i (i (i h5 (i h5 (i (i h5 (i h5 (i h5 (i h5 h4)))) (i (i h4 h4)
  h4)))) (i (i h4 h4) h4)) h4)) (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h4)))) (o (o (s
  2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4))) (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i
  (i h4 h4) h4) h4)))))))

theorem part99 : tree Four.pass direction 25 (L (R (R (R (R (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan99
  decide +kernel

end D4
end Segments.Subdivision
