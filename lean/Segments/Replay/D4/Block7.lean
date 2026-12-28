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

private def plan72 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h5) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2)
  h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5
  h5)) (i (i (i h5 h2) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2)
  h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5
  (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2))
  h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5 h2)) h2) h2)) h2) h2)) (s 2 (i (i (i (i
  h5 (i h5 h5)) (i (i (i h5 (i h5 h2)) h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i
  h5 (i h5 h2)) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5 h2)) h2) h2)) h2)
  h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5 (i h5 h2))) h2) h2)) h2) h2)) (o w2 w2)))))

theorem part72 : tree Four.pass direction 25 (R (R (R (L (R (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan72
  decide +kernel

private def plan73 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i (i h5 h5) (i
  (i h5 h2) h2)) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 h5) (i (i (i h5 h5) (i (i h5 h2) h2)) h2)) h2)
  h2)) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2))))) (o
  (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2))) (o (s 2 (i (i (i h5 (i
  (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i h5 (i (i h5
  h2) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2))) (o (s 2 (i (i (i h5 (i (i h5 h2) h2))
  h2) h2)) (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2))))))

theorem part73 : tree Four.pass direction 25 (L (L (L (R (R (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan73
  decide +kernel

private def plan74 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h5) (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2)))) (o (o (s 2 (i
  (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2))) (o (s 2
  (i (i (i (i h5 h5) (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i (i h5 h5) h2) h2)) h2)
  h2))))) (o (o (o (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i (i h5 h5)
  h2) h2)) h2) h2))) (o (s 2 (i (i (i h5 (i (i (i h5 h5) h2) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i (i h5
  h5) (i (i (i h5 h2) h2) h2)) h2)) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) (i (i (i h5 h5) h2) h2)) h2)
  h2)) (s 2 (i (i (i (i h5 h5) (i (i (i h5 (i h5 h5)) h2) h2)) h2) h2))) (o (o w2 w2) (o w2 w2)))))

theorem part74 : tree Four.pass direction 25 (R (L (L (R (R (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan74
  decide +kernel

private def plan75 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 h2) h2)) h2) h2))) (o
  (s 2 (i (i (i h5 (i (i h5 h4) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 (i (i h4 h4) h2)) h2)) h2) h2))))
  (o (o (s 2 (i (i (i h5 (i (i h5 (i (i h5 h2) h2)) h2)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 (i (i (i h5
  h5) h2) h2)) h2)) h2) h2))) (o (s 2 (i (i (i h5 (i (i h5 (i (i h5 h4) h4)) h2)) h2) h2)) (s 2 (i (i (i
  h5 (i (i h5 (i (i h5 (i h5 h4)) h4)) h2)) h2) h2))))) (o (o (o (s 2 (i (i (i h5 (i (i h5 h4) h2)) h2)
  h2)) (s 2 (i (i (i h5 (i (i h5 h4) h2)) h2) h2))) (o (s 2 (i (i (i h5 (i (i h5 h4) h4)) h2) h2)) (s 2
  (i (i (i h5 (i (i h5 h4) h4)) h2) h2)))) (o (o (s 2 (i (i (i h5 (i (i h5 (i h4 h4)) h4)) h2) h2)) (s 2
  (i (i (i h5 (i (i h5 (i h5 h4)) h4)) h2) h2))) (o (s 2 (i (i (i h5 (i (i h5 h4) h4)) h2) h2)) (s 2 (i
  (i (i h5 (i (i h5 (i h4 h4)) h4)) h2) h2))))))

theorem part75 : tree Four.pass direction 25 (L (R (L (R (R (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan75
  decide +kernel

private def plan76 : Four.Guide :=
  (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2
  (s 2 (i (i (i h4 h2) h2) h2)))))) (o (o (o (s 2 (i (i (i h5 (i (i h5 (i (i h5 h5) h4)) h4)) h2) h2)) (s
  2 (i (i (i h5 (i (i h5 (i (i h5 (i h5 (i h5 h5))) (i (i h4 h4) h4))) (i h4 h2))) h2) h2))) (o (s 2 (i
  (i (i h5 (i (i h5 (i h5 h4)) h4)) h2) h2)) (s 2 (i (i (i h5 (i (i h5 (i h5 h4)) h4)) h2) h2)))) (o (o
  (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i h4 h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i
  h4 h2) h2) h2)))) (o (s 2 (i (i (i h5 (i (i h5 (i (i h5 h5) (i h4 h4))) (i h4 h4))) h2) h2)) (o (s 2 (i
  (i (i h4 h2) h2) h2)) (s 2 (i (i h4 h2) h2)))))))

theorem part76 : tree Four.pass direction 25 (R (R (L (R (R (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan76
  decide +kernel

private def plan77 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 h5) (i (i (i
  h5 h5) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 h5) (i (i (i h5 h5) h2) h2)) h2) h2)) (s 2 (i (i (i (i
  h5 h5) (i (i (i h5 (i h5 h5)) h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h5)
  h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5 h5)) h2) h2)) h2) h2))) (o (s 2 (i
  (i (i (i h5 h5) (i (i (i h5 (i h5 (i h5 h5))) h2) h2)) h2) h2)) (o w2 w2)))) (o (o (o (s 2 (i (i (i (i
  h5 h5) (i (i (i h5 (i h5 h5)) (i (i (i (i h5 (i h5 h5)) h2) h2) h2)) h2)) h2) h2)) (o w2 w2)) (o (o w2
  w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))))

theorem part77 : tree Four.pass direction 25 (L (L (R (R (R (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan77
  decide +kernel

private def plan78 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5 (i h5 (i h5 h2)))) h2) h2)) h2) h2)) (o w2
  w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))) (o (o (o (o w2 w2)
  (o w2 w2)) (o (o w2 (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4
  h2) h2) h2))))) (o (o (o w2 (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i
  (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i
  (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))))))

theorem part78 : tree Four.pass direction 25 (R (L (R (R (R (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan78
  decide +kernel

private def plan79 : Four.Guide :=
  (o (o (o (o (o w2 w2) (o w2 (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i
  (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))))) (o (o (o (s 2
  (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i
  h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i
  h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i
  (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i
  (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2)
  h2) h2))))) (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4
  h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2)
  h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))))))

theorem part79 : tree Four.pass direction 25 (L (R (R (R (R (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan79
  decide +kernel

private def plan80 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2)
  h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))
  (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h4 h2) h2)
  h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o
  (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2
  (i (i (i h4 h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))
  (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s
  2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))))) (o (o (o
  (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i
  (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i
  (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))))))

theorem part80 : tree Four.pass direction 25 (R (R (R (R (R (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan80
  decide +kernel

private def plan81 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 h4) h2)
  h2)) (s 2 (i (i (i h5 h4) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h4) h2)))
  (o (s 2 (i (i (i h5 h4) h2) h2)) (s 2 (i (i (i h5 h4) h4) h2))))) (o (o (o (s 2 (i (i (i h5 (i h4 h4))
  h2) h2)) (s 2 (i (i (i h5 h4) h2) h2))) (o (s 2 (i (i (i h5 (i h5 h4)) h2) h2)) (s 2 (i (i (i h5 (i h4
  h4)) h2) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5
  (i h4 h4)) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i
  (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i
  (i (i h5 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5
  h4) h4) h2))))) (o (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i
  h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5
  h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))))))

theorem part81 : tree Four.pass direction 27 (L (L (L (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan81
  decide +kernel

end D4
end Segments.Subdivision
