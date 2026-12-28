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

private def plan50 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h2) h2) h2) h2)) h2) h2)) (s 2 (i (i (i
  (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h2) h2) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 (i h5
  h5))) (i (i (i (i h5 h2) h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 (i
  h5 h2)) h2) h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 (i h5 h2))
  h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) (i (i (i (i (i h5 h5) (i (i h5 h5)
  h2)) h2) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 (i h5 h2)) h2) h2)
  h2)) h2) h2)) (o w2 w2))))

theorem part50 : tree Four.pass direction 24 (R (L (R (R (R (L (R (R (L (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan50
  decide +kernel

private def plan51 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) (i (i (i (i (i h5 h5) h3) h2) h2) h2)) h2)
  h2)) (s 2 (i (i (i (i (i h5 h5) (i (i h5 h5) (i h5 (i h5 (i h5 h5))))) (i (i (i (i (i (i h5 h5) h3) h3)
  h2) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) (i (i (i (i (i h5 (i h5 h5)) (i
  (i (i h5 h5) h3) h2)) h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i (i h5 h5) (i h5 (i h5 (i h5 h5)))))
  (i (i (i (i (i (i h5 h5) (i (i h5 h5) (i (i h5 h3) h3))) h3) h2) h2) h2)) h2) h2)))) (o (o (s 2 (i (i
  (i (i (i h5 h5) (i (i h5 h5) (i (i h5 h5) (i h5 (i h5 (i h5 h5)))))) h3) h2) h2)) (s 2 (i (i (i (i (i
  h5 h5) (i (i h5 h5) (i (i h5 h5) (i (i h5 h5) (i (i h5 h5) (i (i h5 h3) h3)))))) h3) h2) h2))) (o (o w2
  w2) (o w2 w2)))) (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o
  (o w2 w2) (o w2 w2)))))

theorem part51 : tree Four.pass direction 25 (R (R (R (R (L (R (R (L (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan51
  decide +kernel

private def plan52 : Four.Guide :=
  (o (o (o p p) (o (o p (o p p)) (o p (o (o p p) (o p p))))) (o (o (o p p) (o p p)) (o (o p (o (o p p) (o
  p p))) (o (o p p) (o (o p (o p p)) (o p (o (o p p) (o p p))))))))

theorem part52 : tree Four.pass direction 28 (L (R (R (R (L (L (L (L (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan52
  decide +kernel

private def plan53 : Four.Guide :=
  (o (o (o (o p (o p p)) (o p (o (o p p) (o p p)))) (o (o (o (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i h5
  (i h5 h5)) (i (i h5 (i h5 h5)) (i (i (i h5 h5) h3) h3)))) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i h5
  h5)) (i (i h5 (i h5 h5)) (i (i (i h5 h5) (i (i h5 h5) (i h5 (i h5 h5)))) h3))) h3) h2) h2))) (o (s 2 (i
  (i (i (i (i h5 h5) (i (i h5 h5) (i (i h5 (i h5 h5)) (i (i (i h5 h5) (i h5 (i h5 h3))) h3)))) h3) h2)
  h2)) (s 2 (i (i (i (i (i h5 h5) (i (i h5 (i h5 h5)) (i (i (i h5 h5) (i h5 (i h5 h5))) (i (i (i (i h5
  h5) (i (i h5 (i h5 h5)) h3)) h3) h3)))) h3) h2) h2)))) (o (o (o p w2) (o p w2)) (o (o w2 w2) (o w2
  w2))))) (o (o (o p (o (o p p) (o p p))) (o (o p p) (o (o p w2) (o p w2)))) (o (o (o (o w2 w2) (o w2
  w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))))))

theorem part53 : tree Four.pass direction 26 (L (L (R (R (R (R (L (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan53
  decide +kernel

private def plan54 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i (i (i h5 h5) (i (i h5 h5) (i (i h5 (i h5 h5)) (i (i h5 (i h5 (i h5 h5)))
  (i (i (i (i h5 (i h5 h5)) (i (i (i h5 (i h5 h5)) h3) h3)) h3) h3))))) h3) h2) h2)) (o w2 w2)) (o (o w2
  w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))) (o (o (o (o w2 w2) (o w2 w2)) (o
  (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))))) (o (o (o (o (o w2 w2) (o w2
  w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o (s 2 (i (i (i (i h4 h2) h2)
  h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2)))))) (o (o (o (o w2 w2) (o w2 (s 2 (i (i (i h5 h2) h2)
  h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i (i h4 h2)
  h2) h2) h2)) (s 2 (i (i (i (i h4 h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2
  (i (i (i (i h4 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2)
  h2) h2)))) (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i
  (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))))))))

theorem part54 : tree Four.pass direction 26 (R (L (R (R (R (R (L (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan54
  decide +kernel

private def plan55 : Four.Guide :=
  (o (o (o (o (o p p) (o p p)) (o (o p w2) (o w2 w2))) (o (o (o p p) (o p p)) (o (o w2 w2) (o (s 2 (i (i
  (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))))) (o (o (o (o w2 w2) (o w2 w2)) (o (o
  w2 w2) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))))) (o (o (o (s 2 (i
  (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i
  h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))))))

theorem part55 : tree Four.pass direction 25 (L (L (R (R (R (R (R (L (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan55
  decide +kernel

private def plan56 : Four.Guide :=
  (o (o (o (o (o p (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o p w3)) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o p w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o (s 2 (i (i (i (i h5
  h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i
  (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2)
  h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))))) (o (o (o (s 2
  (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o w3 w3)) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2)))))))

theorem part56 : tree Four.pass direction 25 (R (L (R (R (R (R (R (L (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan56
  decide +kernel

private def plan57 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h4 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part57 : tree Four.pass direction 24 (L (L (R (R (R (R (R (R (L (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan57
  decide +kernel

private def plan58 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part58 : tree Four.pass direction 24 (R (L (R (R (R (R (R (R (L (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan58
  decide +kernel

private def plan59 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part59 : tree Four.pass direction 24 (L (R (R (R (R (R (R (R (L (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan59
  decide +kernel

private def plan60 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i
  (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h2) h2) h2)
  h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5
  h2) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))
  (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2)))) (o (o (s 2 (i (i (i (i
  h5 h2) h2) h2) h2)) (s 2 (i (i (i (i h5 h2) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h2) h2) h2) h2)) (s 2
  (i (i (i (i h5 h2) h2) h2) h2))))))

theorem part60 : tree Four.pass direction 24 (R (R (R (R (R (R (R (R (L (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan60
  decide +kernel

private def plan61 : Four.Guide :=
  (o (o (o (o (o p p) (o p (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i
  (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o p (s 2
  (i (i (i h5 h2) h2) h2))) (o p (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2
  (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))))) (o (o (o
  (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2
  (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2
  (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2
  (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2
  (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i
  h5 h2) h2) h2)))))))

theorem part61 : tree Four.pass direction 27 (L (L (L (L (L (R (L (L (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan61
  decide +kernel

end D4
end Segments.Subdivision
