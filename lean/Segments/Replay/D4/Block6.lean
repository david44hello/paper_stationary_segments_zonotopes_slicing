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

private def plan62 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2)
  h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i (i h5
  h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s
  2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2
  (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i
  h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2
  (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5)
  h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i
  (i (i h5 h5) (i (i h5 h2) h2)) h2) h2)))))))

theorem part62 : tree Four.pass direction 27 (R (L (L (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan62
  decide +kernel

private def plan63 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2))) (o (s 2 (i (i (i h5 h2)
  h2) h2)) (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2))))))

theorem part63 : tree Four.pass direction 26 (L (L (R (L (L (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan63
  decide +kernel

private def plan64 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 (i h4 h2)) h2) h2))) (o (s 2 (i (i (i h5 (i
  (i h4 h2) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h4 h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i h5 (i h4 h2))
  h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 (i h4 h2)) h2) h2)) (s 2 (i (i (i h5 (i h4
  h2)) h2) h2))))) (o (o (o (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h4 h2)
  h2)) h2) h2))) (o (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 (i h4 h2)) h2))
  h2) h2)))) (o (o (s 2 (i (i (i h5 (i (i h4 h4) h2)) h2) h2)) (s 2 (i (i (i h5 (i h4 h4)) h2) h2))) (o
  (s 2 (i (i (i h5 (i (i h5 h4) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h2) h2))))))

theorem part64 : tree Four.pass direction 26 (R (L (R (L (L (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan64
  decide +kernel

private def plan65 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h2)
  h2) h2)) (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2)
  h2)) (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2))) (o (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2)) (s 2
  (i (i (i h5 (i (i h5 (i (i h5 h2) h2)) h2)) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) (i (i h5 h2)
  h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 h5) (i (i h5
  h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i h5 (i (i h5
  h2) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i (i h5 h5) (i (i h5 (i h5 h2)) h2)) h2)) h2) h2))) (o (s 2 (i
  (i (i h5 (i (i (i h5 h5) (i (i h5 h2) h2)) h2)) h2) h2)) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i
  h5 (i (i h5 h2) h2)) h2) h2)))))))

theorem part65 : tree Four.pass direction 26 (L (R (R (L (L (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan65
  decide +kernel

private def plan66 : Four.Guide :=
  (o (o (o (s 2 (i (i (i h5 (i (i h5 (i h5 h2)) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 (i h5 h4)) h2))
  h2) h2))) (o (s 2 (i (i (i h5 (i (i h5 (i (i h5 (i h5 (i h5 (i h5 h5)))) (i (i (i (i (i h5 h2) h2) h2)
  h2) h2))) h2)) h2) h2)) (o (s 2 (i (i (i h5 (i h4 h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h4 h2) h2)) h2)
  h2))))) (o (o (s 2 (i (i (i h5 (i (i h5 (i h4 h4)) h4)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h2)
  h2))) (o (s 2 (i (i (i h5 (i (i h5 (i h5 h4)) h4)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 (i h5 h4)) h4))
  h2) h2)))))

theorem part66 : tree Four.pass direction 25 (L (R (R (R (L (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan66
  decide +kernel

private def plan67 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i (i h4 h2) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h4 h2) h2)) h2) h2))) (o
  (s 2 (i (i (i h5 (i (i h4 h2) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h4 h2) h2)) h2) h2)))) (o (o (s 2 (i
  (i (i h5 (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2))) (o (s 2 (i (i (i h5 (i
  (i h4 h2) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h2)) h2) h2))))) (o (o (s 2 (i (i (i h5 (i (i h5
  (i h5 (i (i h5 (i h5 (i h5 (i (i h5 (i h5 (i h5 h4))) (i h4 h4))))) (i (i (i h4 h4) h4) h4)))) (i (i h4
  h4) h2))) h2) h2)) (s 2 (i (i (i h5 (i (i h5 (i h5 (i h4 h4))) (i h4 h4))) h2) h2))) (o (o (s 2 (i (i
  (i h5 (i (i h4 h4) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h2)) h2) h2))) (o (s 2 (i (i (i h5 (i (i
  h4 h4) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h4) h4)) h2) h2))))))

theorem part67 : tree Four.pass direction 25 (R (R (R (R (L (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan67
  decide +kernel

private def plan68 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5
  h5) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2
  (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2))))))

theorem part68 : tree Four.pass direction 26 (L (L (L (R (L (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan68
  decide +kernel

private def plan69 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i (i h5
  h5) (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2))) (o (s 2 (i (i (i (i
  h5 h5) (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i (i h5 h5) h2) h2)) h2) h2))))) (o (o (o
  (s 2 (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2)))
  (o (s 2 (i (i (i (i h5 h5) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5
  h5) h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) (i (i (i h5 h5) h2) h2)) h2) h2)) (s 2 (i (i (i
  (i h5 (i h5 h5)) (i (i (i h5 h5) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5
  h5)) h2) h2)) h2) h2)) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2)
  h2)))))))

theorem part69 : tree Four.pass direction 26 (R (L (L (R (L (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan69
  decide +kernel

private def plan70 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i (i h5 h2) h2) h2)) h2)
  h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5
  h5)) (i (i (i h5 h2) h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) (i (i (i h5 h2) h2) h2)) h2)
  h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5
  h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5 h2)) h2) h2))
  h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i
  h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2)
  h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5 h2)) h2) h2)) h2) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5 h2)) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i
  h5 (i h5 (i h5 h2))) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h5) (i (i h5
  h5) (i (i (i h5 h5) (i (i h5 h2) h2)) h2))) h2) h2)) h2) h2)) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2))
  (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)))))))

theorem part70 : tree Four.pass direction 26 (L (R (L (R (L (L (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan70
  decide +kernel

private def plan71 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h5) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5
  h5)) (i (i (i h5 (i h5 h5)) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5 (i
  h5 h2))) h2) h2)) h2) h2)) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2)
  h2))))) (o (o (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i
  (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2)))) (o (o
  (s 2 (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i (i h5 h2) h2) h2)) h2)
  h2))) (o (s 2 (i (i (i (i h5 h5) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i
  (i h5 h2) h2) h2)) h2) h2))))))

theorem part71 : tree Four.pass direction 25 (L (R (R (L (R (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan71
  decide +kernel

end D4
end Segments.Subdivision
