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

private def plan100 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2))) (o (s 2 (i (i (i h4 h4) h4)
  h2)) (s 2 (i (i (i h4 h4) h4) h2)))) (o (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2)))
  (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h2))))) (o (o (o (s 2 (i (i (i h4 h4) h4)
  h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2)))) (o
  (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h2))) (o (s 2 (i (i (i h5 h4) h4) h2)) (s 2
  (i (i (i h5 h4) h4) h2)))))) (o (o (o (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h4)))
  (o (s 2 (i (i (i h4 h4) h4) h2)) (s 2 (i (i (i h4 h4) h4) h4)))) (o (o (s 2 (i (i (i h4 h4) h4) h4)) (s
  2 (i (i (i h4 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))))) (o (o (o
  (s 2 (i (i (i h5 h4) h4) h2)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i
  (i (i h5 h4) h4) h4)))) (o (o (s 2 (i (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4))) (o (s 2 (i
  (i (i h5 h4) h4) h4)) (s 2 (i (i (i h5 h4) h4) h4)))))))

theorem part100 : tree Four.pass direction 25 (R (R (R (R (R (R (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan100
  decide +kernel

private def plan101 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h5) (i (i h5 (i h5 h2)) h2)) h2) h2)) h2)
  h2)) (o (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)))) (o (o
  (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2))) (o (s 2 (i (i
  (i (i h5 (i h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2))))) (o (o (o (s 2 (i (i (i
  (i h5 (i h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5
  h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2)
  h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5
  h5)) (i (i (i h5 h2) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2)
  h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2))))))

theorem part101 : tree Four.pass direction 25 (L (L (L (L (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan101
  decide +kernel

private def plan102 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2)
  h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i
  h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2)
  h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h2) h2) h2) h2)) h2) h2))) (o (s
  2 (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h5) h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 (i h5
  h5))) (i (i (i (i h5 h5) h2) h2) h2)) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5
  h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2))) (o (s 2 (i (i
  (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i
  h5 h5) (i (i h5 h2) h2)) h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5
  h5) h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 (i h5 h5)) (i (i (i h5
  h2) h2) h2)) h2) h2)) h2) h2))) (o (o w2 w2) (o w2 w2)))))

theorem part102 : tree Four.pass direction 25 (R (L (L (L (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan102
  decide +kernel

private def plan103 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5
  h5)) (i (i (i h5 h2) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2)
  h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5 h2)) h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h5) (i (i
  h5 h2) h2)) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h5) (i (i h5 h5) h2))
  h2) h2)) h2) h2)) (o w2 w2)))) (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5 (i (i h5 h2)
  h2))) h2) h2)) h2) h2)) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o
  w2 w2)))))

theorem part103 : tree Four.pass direction 25 (L (R (L (L (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan103
  decide +kernel

private def plan104 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h5) (i (i h5 (i h5 h2)) h2)) h2) h2))
  h2) h2)) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))) (o (o
  (o (o w2 w2) (o w2 w2)) (o (o w2 (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2
  (i (i (i h5 h2) h2) h2))))) (o (o (o w2 (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2))
  (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o
  (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))))))

theorem part104 : tree Four.pass direction 25 (R (R (L (L (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan104
  decide +kernel

private def plan105 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h5) h2) h2) h2)) h2) h2)) (s 2 (i
  (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 (i h5 (i h5 h2))) h2) h2) h2)) h2) h2))) (o (s 2 (i (i (i
  (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 (i h5 h5)) h2) h2) h2)) h2) h2)) (o w2 w2))) (o (o (o w2 w2) (o
  w2 w2)) (o (o w2 w2) (o w2 w2)))) (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2
  w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))))) (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o
  (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))) (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 (s 2 (i (i (i
  h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o w2 (s 2 (i
  (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i
  (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5
  h2) h2) h2))))))))

theorem part105 : tree Four.pass direction 26 (L (R (L (L (L (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan105
  decide +kernel

private def plan106 : Four.Guide :=
  (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 (s 2 (i (i (i h5 h2) h2) h2))) (o w2 (s 2 (i (i (i h5 h2) h2)
  h2))))) (o (o (o w2 w2) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i
  (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5
  h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i
  (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5
  h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i
  h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2)
  h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2)
  h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))))))

theorem part106 : tree Four.pass direction 25 (L (R (R (L (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan106
  decide +kernel

private def plan107 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2)
  h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h4
  h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s
  2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2)
  h2)))) (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i
  (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h4 h2) h2)
  h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i
  h4 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))))))

theorem part107 : tree Four.pass direction 25 (R (R (R (L (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan107
  decide +kernel

private def plan108 : Four.Guide :=
  (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2)
  h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o w2 (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5
  h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2)
  h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i
  h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h4 h2)
  h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2)
  h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2)
  h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2)
  h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2)
  h2)))))))

theorem part108 : tree Four.pass direction 25 (L (L (L (R (L (L (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan108
  decide +kernel

end D4
end Segments.Subdivision
