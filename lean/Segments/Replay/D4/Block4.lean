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

private def plan34 : Four.Guide :=
  (o (o (o (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3
  h4)))) (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 (i h4 h4)) (s 3 (i h4 h4)))) (o (o (s 3 h4) (s 3 h4)) (o (s
  3 (i h4 h4)) (s 3 (i h4 h4)))))) (o (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4)
  (s 3 h4)) (o (s 3 h4) (s 3 h4)))) (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) (s
  3 h4)) (o (s 3 h4) (s 3 h4)))))) (o (o (o (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i h4 h4)) (s
  3 (i h4 h4)))) (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i h4 h4)) (s 3 (i h4 h4))))) (o (o (o (s
  3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4)))) (o (o (s 3 (i h4 h4))
  (s 3 (i h4 h4))) (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4)))))) (o (o (o (o (s 3 (i h4 h4)) (s 3
  (i h4 h4))) (o (s 3 (i h4 h4)) (s 3 (i h4 h4)))) (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i h4
  h4)) (s 3 (i h4 h4))))) (o (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i
  h4 h4) h4)))) (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4)
  h4))))))))

theorem part34 : tree Four.pass direction 28 (R (R (L (R (L (R (R (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan34
  decide +kernel

private def plan35 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o w3 (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (s 3 h4) w3) (o (s 3 h4)
  w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3)
  (o w3 w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  (o (o w3 w3) (o w3 w3)) w3) (o (o (s 3 (i (i h5 h3) h3)) (s 3 (i (i h5 (i (i (i h5 h3) h3) h3)) h3)))
  (s 3 (i (i h5 h3) h3)))) (o (o w3 w3) (o w3 w3)))))

theorem part35 : tree Four.pass direction 29 (L (R (R (L (R (R (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan35
  decide +kernel

private def plan36 : Four.Guide :=
  (o (o (o (o (o (o (s 3 h4) (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o w3 w3) (o w3 w3))) (o (o (o (s 3 h4)
  (s 3 h4)) (o (s 3 h4) (s 3 h4))) (o (o (s 3 h4) w3) (o (s 3 h4) w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o (s 3 (i h4
  h4)) (s 3 (i h4 h4))) (o (s 3 (i h4 h4)) (s 3 (i h4 h4)))) (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s
  3 (i h4 h4)) (s 3 (i h4 h4))))) (o (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i (i h4 h4) h4)) (s
  3 (i (i h4 h4) h4)))) (o (o (s 3 (i h4 h4)) (s 3 (i h4 h4))) (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4
  h4) h4)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (s 3 (i h4 h4)) w3) (o (s
  3 (i (i h4 h4) h4)) w3)) (o (o w3 w3) (o w3 w3))))))

theorem part36 : tree Four.pass direction 28 (L (R (R (R (L (R (R (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan36
  decide +kernel

private def plan37 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (s 3 (i (i (i h5 (i h5 h3)) h3) h3))) (o (o (o w3 w3) (o w3 w3)) (o
  (s 3 (i (i h5 h3) h3)) (s 3 (i (i h5 h3) h3))))) (o (o w3 w3) (o (s 3 (i (i (i h5 h3) h3) h3)) w3))) (o
  (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3)))) (o (o (s 3 (i (i (i h5 (i h5 h3)) h3) h3)) w3) (o (o (s 3 (i (i (i h5 (i h5 (i h5 h3))) h3) h3))
  (o w3 w3)) (s 3 (i (i (i h5 h3) h3) h3))))))

theorem part37 : tree Four.pass direction 28 (R (R (R (R (L (R (R (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan37
  decide +kernel

private def plan38 : Four.Guide :=
  (o (o (o (o (o (o w3 p) (o w3 w3)) (o (o p p) (o w3 p))) (o (o (o (o w3 (o w3 w3)) w3) (o (o (o w3 w3)
  (o w3 w3)) w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o p (o p p)) p) (o (o (o w3 p) (o w3 w3)) (o w3 (o w3
  w3))))) (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3)))) (o (o w3 w3) (o (o w3 (o w3 w3)) w3))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o
  w3 w3)) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part38 : tree Four.pass direction 32 (R (R (R (R (L (L (L (L (L (L start)))))))))) = true := by
  apply Four.tree_of_quick plan38
  decide +kernel

private def plan39 : Four.Guide :=
  (o p (o (o p (o (o (o (o p (o w3 p)) (o p (o p p))) (o (o (o w3 w3) (o (o (o w3 w3) (o w3 w3)) w3)) (o
  (o w3 w3) (o w3 w3)))) (o (o p p) (o (o (o p p) (o w3 w3)) w3)))) (o p (o (o p (o w3 p)) (o p (o p
  p))))))

theorem part39 : tree Four.pass direction 36 (R (L (L (L (L (L start)))))) = true := by
  apply Four.tree_of_quick plan39
  decide +kernel

private def plan40 : Four.Guide :=
  (o (o p p) (o p (o p p)))

theorem part40 : tree Four.pass direction 30 (L (L (L (L (L (L (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan40
  decide +kernel

private def plan41 : Four.Guide :=
  (o (o p (o p p)) (o (o p (o (o p p) (o p (o p p)))) (o (o p (o p p)) (o (o p (o (o p p) (o p p))) (o p
  (o (o p p) (o p (s 2 (i (i (i (i h5 h5) h2) h2) h2)))))))))

theorem part41 : tree Four.pass direction 29 (L (R (L (L (L (L (L (L (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan41
  decide +kernel

private def plan42 : Four.Guide :=
  (o (o (o p p) (o p p)) (o (o (o (o p p) (o p p)) (o (o (o p (o p p)) (o (o p (s 2 (i (i (i (i h5 h5)
  h2) h2) h2))) (o p (s 2 (i (i (i (i h5 h5) h2) h2) h2))))) (o (o (o p p) (o p p)) (o (o (s 2 (i (i (i
  (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5 h5) h2) h2) h2))) (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s
  2 (i (i (i (i h5 h5) h2) h2) h2))))))) (o (o (o p p) (o p (o p (o p p)))) (o (o (o (o p p) (o p (s 2 (i
  (i (i (i h5 (i h5 h5)) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h2) h2) h2)) (s 2 (i (i (i (i h5
  h5) h2) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2)
  h2))))) (o (o (o p (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2))) (o p (s 2 (i (i (i
  (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5
  h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2))) (o (s 2 (i (i
  (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2)
  h2) h2)) h2) h2)))))))))

theorem part42 : tree Four.pass direction 29 (R (R (L (L (L (L (L (L (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan42
  decide +kernel

private def plan43 : Four.Guide :=
  (o (o p (o (o p p) (o p p))) (o (o p (o p p)) (o (o p p) (o p p))))

theorem part43 : tree Four.pass direction 30 (L (R (L (L (L (L (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan43
  decide +kernel

private def plan44 : Four.Guide :=
  (o (o p (o p (o p p))) (o p (o (o p p) (o p p))))

theorem part44 : tree Four.pass direction 28 (L (L (R (R (L (L (L (L (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan44
  decide +kernel

private def plan45 : Four.Guide :=
  (o (o p (o (o p p) (o p p))) (o p (o (o p (o p p)) (o p (o (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2))
  (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h2) h2) h2)))))))

theorem part45 : tree Four.pass direction 26 (L (L (R (L (R (R (L (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan45
  decide +kernel

private def plan46 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h5) h2) h2) h2)) h2) h2)) (s 2 (i (i (i
  (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h5) h2) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 (i h5
  h5))) (i (i (i (i h5 (i h5 h5)) h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i
  h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2)) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5)))
  (i (i (i (i h5 h5) h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h5) (i (i
  h5 h2) h2)) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 (i h5 h5)) (i (i
  (i h5 (i h5 h5)) h2) h2)) h2) h2)) h2) h2)) (o (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)) (s 2 (i (i
  (i (i h5 (i h5 h5)) h2) h2) h2))))))

theorem part46 : tree Four.pass direction 25 (L (R (L (R (L (R (R (L (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan46
  decide +kernel

private def plan47 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h5)) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) h2)
  h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2)
  h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h2) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2)
  h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) (i (i (i h5 h2) h2) h2)) h2) h2))))))

theorem part47 : tree Four.pass direction 25 (R (R (L (R (L (R (R (L (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan47
  decide +kernel

private def plan48 : Four.Guide :=
  (o (o (o (o p p) (o p p)) (o (o p (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h2) h2) h2)) (s 2 (i (i (i
  (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h2) h2) h2) h2)) h2) h2)))) (o (o p p) (o (s 2 (i (i (i (i (i h5
  h5) (i h5 (i h5 h5))) (i (i (i (i h5 h2) h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i (i h5 h5) (i h5 (i h5
  (i h5 h5)))) (i (i (i (i (i h5 h5) h2) h2) h2) h2)) h2) h2)))))) (o (o (o p p) (o p p)) (o (o (o (s 2
  (i (i (i (i (i h5 h5) (i (i h5 h5) (i h5 (i h5 h5)))) h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) (i (i h5
  h5) (i h5 (i h5 (i h5 h5))))) h3) h2) h2))) (o (s 2 (i (i (i (i (i h5 h5) (i h5 (i h5 (i h5 h5)))) (i
  (i (i (i (i h5 h3) h3) h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i (i h5 h5) (i (i h5 h5) (i h5 (i h5 (i h5
  h5))))) h3) h2) h2)))) (o (o (s 2 (i (i (i (i (i h5 h5) (i (i h5 h5) (i (i h5 h5) (i (i h5 h5) (i h5
  h3))))) h3) h2) h2)) (s 2 (i (i (i (i (i h5 (i h5 h5)) (i (i h5 h5) (i (i h5 h5) (i (i h5 (i h5 h5))
  h3)))) h3) h2) h2))) (o (s 2 (i (i (i (i (i h5 h5) (i (i h5 h5) (i (i h5 h5) (i h5 (i h5 (i h5 h5))))))
  h3) h2) h2)) (s 2 (i (i (i (i (i h5 h5) (i (i h5 h5) (i (i h5 h5) (i (i h5 h5) (i (i h5 h3) h3))))) h3)
  h2) h2)))))))

theorem part48 : tree Four.pass direction 26 (L (R (R (L (R (R (L (L (L (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan48
  decide +kernel

private def plan49 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h2) h2) h2)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i
  (i (i h5 h2) h2) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h2) h2) h2)
  h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h2) h2) h2) h2)) h2) h2)))) (o (o (s
  2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 h2) h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5
  (i h5 (i h5 h5)))) (i (i (i (i h5 h2) h2) h2) h2)) h2) h2))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5)))
  (i (i (i (i h5 h2) h2) h2) h2)) h2) h2)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i h5 (i h5
  h2)) h2) h2) h2)) h2) h2)))))

theorem part49 : tree Four.pass direction 24 (L (L (R (R (R (L (R (R (L (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan49
  decide +kernel

end D4
end Segments.Subdivision
