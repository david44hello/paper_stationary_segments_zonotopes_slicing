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

private def plan82 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h5 h4)) h2) h2)) (s 2 (i (i (i h5 (i h5 h4)) h4) h2))) (o (s 2 (i (i (i
  h5 (i (i h5 h4) h4)) h2) h2)) (s 2 (i (i (i h5 (i h5 h4)) h4) h2)))) (o (o (s 2 (i (i (i h5 (i h5 h4))
  h4) h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h2))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h2)) (s 2 (i (i (i h5
  (i h5 h4)) h4) h2))))) (o (o (o (s 2 (i (i (i h5 (i (i h5 (i h5 h4)) h4)) (i h4 h2)) h2)) (s 2 (i (i (i
  h5 (i (i h5 h5) h4)) (i h4 h2)) h2))) (o (s 2 (i (i (i h5 (i (i h5 (i h5 (i h5 h4))) (i h4 h4))) (i h4
  h2)) h2)) (s 2 (i (i (i h5 (i (i h5 (i h5 h5)) (i h4 h4))) (i h4 h2)) h2)))) (o (o (s 2 (i (i (i h5 (i
  h5 h4)) h4) h2)) (s 2 (i (i (i h5 (i h5 h4)) h4) h2))) (o (s 2 (i (i (i h5 (i (i h5 h5) h4)) (i h4 h2))
  h2)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h2)) h2))))))

theorem part82 : tree Four.pass direction 26 (L (R (L (L (R (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan82
  decide +kernel

private def plan83 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h4 h4)) h4) h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h2))) (o (s 2 (i (i (i
  h5 (i h5 h4)) h4) h2)) (s 2 (i (i (i h5 (i h5 h4)) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2
  (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 (i h4 h4)) h4) h2)) (s 2 (i (i (i h5 (i h4 h4)) h4)
  h2))))) (o (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h2)) (s 2 (i (i (i h5 (i h5 h4)) h4) h2))) (o (s 2 (i
  (i (i h5 (i h5 h4)) (i h4 h2)) h2)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h2)))) (o (o (s 2 (i (i (i
  h5 (i h5 h4)) h4) h2)) (s 2 (i (i (i h5 (i h5 h4)) h4) h2))) (o (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4))
  h2)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h2))))))

theorem part83 : tree Four.pass direction 26 (R (R (L (L (R (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan83
  decide +kernel

private def plan84 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4)))
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4))))) (o (o (o (s 2 (i (i (i h5 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h4)))) (o
  (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2
  (i (i (i h5 h4) h4) h4)))))) (o (o (o (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4)))
  (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4)))) (o (o (s 2 (i (i (i h4 h4) h4) h4)) (s
  2 (i (i (i h4 h4) h4) h4))) (o (s 2 (i (i (i h4 h4) h4) h4)) (s 2 (i (i (i h4 h4) h4) h4))))) (o (o (o
  (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i
  (i (i h5 h4) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i
  (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))))))

theorem part84 : tree Four.pass direction 27 (L (R (L (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan84
  decide +kernel

private def plan85 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 (i h4 h4))
  h4) h2)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5
  h4) h4) h4))) (o (s 2 (i (i (i h5 (i h4 h4)) h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4))))) (o (o (o
  (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h5
  h4)) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)))) (o (o (s 2 (i (i (i h5 (i h5 h4))
  h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) h4) h4))) (o (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)) (s 2 (i
  (i (i h5 (i h5 h4)) (i h4 h4)) h4))))))

theorem part85 : tree Four.pass direction 26 (L (R (R (L (R (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan85
  decide +kernel

private def plan86 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 (i h4 h4))
  h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5
  h4) h4) h4))) (o (s 2 (i (i (i h5 (i h4 h4)) h4) h4)) (s 2 (i (i (i h5 (i h4 h4)) h4) h4))))) (o (o (o
  (s 2 (i (i (i h5 (i h5 h4)) h4) h4)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4))) (o (s 2 (i (i (i h5
  (i h5 h4)) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4)))) (o (o (s 2 (i (i (i h5 (i h5
  h4)) (i h4 h4)) h4)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h4))) (o (s 2 (i (i (i h5 (i h5 h4)) (i h4
  h4)) h4)) (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h4))))))

theorem part86 : tree Four.pass direction 26 (R (R (R (L (R (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan86
  decide +kernel

private def plan87 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i (i h4 h4) h4)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h2) h2))) (s
  2 (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h4 h4) h4) h4) h4))) (i h4 h2)) h2))) (o (o (s 2
  (i (i (i h5 (i (i h5 h4) h4)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h2) h2))) (o (s 2 (i (i (i h5
  (i (i h5 h4) h4)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2))))) (o (o (s 2 (i (i (i h5 (i (i
  h5 (i h5 h5)) (i (i h4 h4) h4))) (i h4 h2)) h2)) (s 2 (i (i (i h5 (i (i h5 h5) (i h4 h4))) (i h4 h2))
  h2))) (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h2)) (s 2 (i (i (i h5 (i h5 h4)) h4) h2))) (s 2 (i (i (i h5
  (i (i h5 (i h5 h5)) (i (i (i (i h5 h5) h4) h4) h4))) (i h4 h2)) h2)))))

theorem part87 : tree Four.pass direction 25 (L (L (L (L (R (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan87
  decide +kernel

private def plan88 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i (i h5 (i h4 h4)) h4)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 (i h5 h4))
  h4)) h2) h2))) (o (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5 (i h4 h4)) h4))
  h4) h2)))) (o (o (s 2 (i (i (i h5 (i (i h5 (i h5 h4)) h4)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 (i h5 (i
  (i h4 h4) h4))) (i h4 h4))) (i h4 h2)) h2))) (o (s 2 (i (i (i h5 (i (i h5 (i h5 h4)) h4)) h4) h2)) (s 2
  (i (i (i h5 (i (i h5 (i h5 h4)) h4)) h4) h2))))) (o (o (o (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2))
  (s 2 (i (i (i h5 (i (i h5 h4) h4)) h4) h2))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h2)) (s 2 (i (i (i h5
  (i (i h5 h4) h4)) h4) h2)))) (o (o (s 2 (i (i (i h5 (i (i h5 h5) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i
  h5 (i h5 h4)) h4)) h4) h2))) (o (s 2 (i (i (i h5 (i (i h5 h5) h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5
  h5) h4)) h4) h2))))))

theorem part88 : tree Four.pass direction 25 (R (L (L (L (R (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan88
  decide +kernel

private def plan89 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4 h4)) h2)) (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4
  h4)) h2))) (o (s 2 (i (i (i h5 (i (i h5 h5) (i (i (i h5 h4) h4) h4))) (i h4 h4)) h2)) (s 2 (i (i (i h5
  (i (i h5 h5) (i (i (i h5 h4) h4) h4))) (i h4 h4)) h2)))) (o (o (s 2 (i (i (i h5 (i h5 (i h4 h4))) (i h4
  h4)) h2)) (s 2 (i (i (i h5 (i h5 h4)) (i h4 h4)) h2))) (o (s 2 (i (i (i h5 (i h5 (i (i h5 h4) h4))) (i
  h4 h4)) h2)) (s 2 (i (i (i h5 (i h5 (i (i h5 h4) h4))) (i h4 h4)) h2))))) (o (o (o (o (s 2 (i (i (i h5
  (i h5 h4)) h4) h2)) (s 2 (i (i (i h5 (i h5 h4)) h4) h2))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h2)) (s 2
  (i (i (i h5 (i h5 h4)) h4) h2)))) (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h2)) (s 2 (i (i (i h5 (i (i h5
  h5) h4)) h4) h2))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h2)) (s 2 (i (i (i h5 (i h5 h4)) h4) h2))))) (o
  (o (o (s 2 (i (i (i h5 (i h5 h4)) h4) h2)) (s 2 (i (i (i h5 (i h5 h4)) h4) h2))) (s 2 (i (i (i h5 (i h5
  (i (i (i h5 h5) (i (i (i h5 (i h5 h4)) h4) h4)) h4))) (i (i h4 h4) h4)) h4))) (o (o (s 2 (i (i (i h5 (i
  h5 h4)) h4) h2)) (s 2 (i (i (i h5 (i h5 h4)) h4) h2))) (o (s 2 (i (i (i h5 (i h5 h4)) h4) h2)) (s 2 (i
  (i (i h5 (i h5 h4)) h4) h2)))))))

theorem part89 : tree Four.pass direction 26 (R (L (L (R (R (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan89
  decide +kernel

private def plan90 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i (i h5 (i h5 (i (i h5 (i h5 h4)) h4))) (i h4 h4))) (i h4 h2)) h2)) (o (s
  2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (s 2 (i (i (i h5 (i (i h5 (i h5 (i h5
  h4))) (i h4 h4))) (i h4 h2)) h2)) (s 2 (i (i (i h5 (i (i h5 (i h5 (i (i h5 h5) (i (i (i h4 h4) h4)
  h4)))) (i (i h4 h4) h4))) (i h4 h2)) h2)))) (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2)
  h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2)
  h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2)
  h2)))))) (o (o (o (s 2 (i (i (i h5 (i (i h5 (i h5 (i h4 h4))) (i h4 h4))) (i h4 h2)) h2)) (s 2 (i (i (i
  h5 (i (i h5 (i h5 (i h5 h4))) (i h4 h4))) (i h4 h2)) h2))) (o (s 2 (i (i (i h5 (i (i h5 (i h5 h4)) h4))
  (i h4 h2)) h2)) (s 2 (i (i (i h5 (i (i h5 (i h5 h5)) (i h4 h4))) (i h4 h2)) h2)))) (o (o (s 2 (i (i (i
  h5 (i (i h5 (i h5 (i h5 (i (i h5 h5) (i (i h4 h4) h4))))) (i (i (i h4 h4) h4) h4))) (i h4 h2)) h2)) (o
  (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (s 2 (i (i (i h5 (i (i h5 (i h5 (i h5
  h5))) (i (i h4 h4) h4))) (i h4 h2)) h2)) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h4) h2)
  h2)))))))

theorem part90 : tree Four.pass direction 25 (L (L (R (L (R (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan90
  decide +kernel

private def plan91 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2)
  h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))
  (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h4 h2) h2)
  h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o
  (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2
  (i (i (i h4 h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))
  (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h4) h2) h2)) (s
  2 (i (i (i h4 h4) h2) h2))) (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))))) (o (o (o
  (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))) (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i
  (i (i h4 h4) h2) h2)))) (o (o (s 2 (i (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2))) (o (s 2 (i
  (i (i h4 h4) h2) h2)) (s 2 (i (i (i h4 h4) h2) h2)))))))

theorem part91 : tree Four.pass direction 25 (R (L (R (L (R (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan91
  decide +kernel

end D4
end Segments.Subdivision
