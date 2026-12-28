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

private def plan1 : Four.Guide :=
  (o (o (o (o p (o p p)) p) (o (o (o p p) (o p p)) (o p (o p p)))) p)

theorem part1 : tree Four.pass direction 35 (L (L (L (L (L (L (L start))))))) = true := by
  apply Four.tree_of_quick plan1
  decide +kernel

private def plan2 : Four.Guide :=
  (o (o p p) (o (o p p) (o p (o p p))))

theorem part2 : tree Four.pass direction 32 (L (L (L (R (L (L (L (L (L (L start)))))))))) = true := by
  apply Four.tree_of_quick plan2
  decide +kernel

private def plan3 : Four.Guide :=
  (o (o p (o p p)) (o p (o (o (o p p) (o (o p (o p p)) (o (o p p) (o (o p w2) (o w2 w2))))) (o p (o (o p
  (o (o p (o p p)) p)) p)))))

theorem part3 : tree Four.pass direction 31 (L (R (L (L (R (L (L (L (L (L (L start))))))))))) = true := by
  apply Four.tree_of_quick plan3
  decide +kernel

private def plan4 : Four.Guide :=
  (o (o p (o (o p p) (o p (o p p)))) (o p (o (o p (o (o p p) (o p (o p (o p p))))) (o p (o (o p (o (o p
  p) (o p p))) (o p (o (o p p) (o p p))))))))

theorem part4 : tree Four.pass direction 30 (L (R (R (L (L (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan4
  decide +kernel

private def plan5 : Four.Guide :=
  (o (o (o (o (o p (o p p)) (o p (o w2 (o p p)))) (o (o (o w2 w2) (o w2 (o p p))) (o (o (o p p) (o p p))
  (o (o p p) (o p p))))) (o (o (o p (o (o p p) (o p p))) (o (o p (o p p)) (o (o p p) (o p p)))) (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o
  p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o p p) (o (o (o p
  p) (o p p)) (o p (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p))
  (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p)
  (o p p)))))))

theorem part5 : tree Four.pass direction 29 (L (R (R (R (L (L (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan5
  decide +kernel

private def plan6 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o p p) (o p
  p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p
  p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p w2))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o
  p p))) (o (o (o p p) (o p p)) (o (o p p) (o p w2)))) (o (o (o (o p p) (o p w2)) (o (o w2 w2) (o w2
  w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))))))

theorem part6 : tree Four.pass direction 29 (R (R (R (R (L (L (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan6
  decide +kernel

private def plan7 : Four.Guide :=
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p (o (o p p) (o p p))) (o p
  (o (o p p) (o p (o p (o p p))))))))

theorem part7 : tree Four.pass direction 32 (L (R (L (R (L (L (L (L (L (L start)))))))))) = true := by
  apply Four.tree_of_quick plan7
  decide +kernel

private def plan8 : Four.Guide :=
  (o (o (o (o p p) (o p p)) (o (o (o (o p p) (o p p)) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o
  (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o p (o p (o p p))) (o p (o (o p p) (o p p)))) (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))))) (o (o (o p (o
  p (o p p))) (o p (o (o p p) (o p (o p (o p p)))))) (o (o (o (o p (o (o p p) (o p p))) (o (o (o p p) (o
  p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o
  p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o
  p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p w2))) (o (o (o p p) (o p w2)) (o (o w2 w2) (o w2
  w2))))))))

theorem part8 : tree Four.pass direction 30 (L (L (R (R (L (R (L (L (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan8
  decide +kernel

private def plan9 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o
  p p)) (o (o p w2) (o w2 w2))) (o (o (o p w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))))) (o (o (o (o (o (o p
  p) (o p w2)) (o (o w2 w2) (o w2 w2))) (o (o (o p w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))) (o (o (o (o
  w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))))) (o (o
  (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2
  w2)))) (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 (o w2 w2)))) (o (o (o w2 w2) (o w2 (s 2 h4)))
  (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))))))))

theorem part9 : tree Four.pass direction 29 (L (R (L (R (R (L (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan9
  decide +kernel

private def plan10 : Four.Guide :=
  (o (o (o (o (o (o p p) (o p p)) (o (o p w2) (o p w2))) (o (o (o p p) (o p w2)) (o (o w2 w2) (o w2
  w2)))) (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2)
  (o w2 w2))))) (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o
  (o w2 w2) (o w2 w2)))) (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2
  w2)) (o (o w2 (s 2 h4)) (o (s 2 h4) (s 2 h4)))))))

theorem part10 : tree Four.pass direction 28 (L (R (R (L (R (R (L (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan10
  decide +kernel

private def plan11 : Four.Guide :=
  (o (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 (s 2
  h4)) (o (s 2 h4) (s 2 h4))))) (o (o (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (o w2 w2) (o
  w2 (s 2 h4))) (o (o w2 w2) (o (s 2 h4) (s 2 h4))))) (o (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4)))
  (o (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4)))))))
  (o (o (o (o (o w2 (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4)))) (o
  (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))))) (o (o
  (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (s 2 h4) (o (s 2 h4) (s 2 h4))) (o (s 2 h4) (o (s
  2 h4) (s 2 h4))))) (o (o (o (s 2 h4) (s 2 h4)) (o (s 2 h4) (s 2 h4))) (o (o (s 2 h4) (o (s 2 h4) (s 2
  h4))) (o (s 2 h4) (o (s 2 h4) (s 2 h4))))))))

theorem part11 : tree Four.pass direction 28 (R (R (R (L (R (R (L (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan11
  decide +kernel

private def plan12 : Four.Guide :=
  (o (o (o (o p p) (o (o p (o (o p p) (o p p))) (o p (o (o p p) (o p p))))) (o (o (o p p) (o p p)) (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p w2) (o w2 w2)))))) (o (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p w2) (o w2 w2)))) (o (o (o (o w2
  w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))))) (o (o (o
  (o (o p w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))) (o
  (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o w2 w2))) (o (o (o w2 w2) (o w2 (s 2 (i (i (i h4 h2) h2)
  h2)))) (o (o (s 2 (i (i h4 h2) h2)) (s 2 (i (i h4 h2) h2))) (o (s 2 (i (i h4 h2) h2)) (s 2 (i (i h4 h2)
  h2)))))))))

theorem part12 : tree Four.pass direction 29 (L (L (R (R (R (L (R (L (L (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan12
  decide +kernel

private def plan13 : Four.Guide :=
  (o (o (o (o p (o p p)) (o p (o (o p p) (o p p)))) (o (o (o (o p w2) (o w2 w2)) (o (o w2 w2) (o w2 w2)))
  (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2)
  h2))))))) (o (o (o p (o (o p (s 2 (i (i (i h5 h2) h2) h2))) (o p (s 2 (i (i (i h5 h2) h2) h2))))) (o (o
  p (o p p)) (o (o p (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2)
  h2) h2)))))) (o (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i
  h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5
  h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))) (o (o (o (s 2 (i (i (i
  h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2)
  h2) h2)))) (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))) (o (s 2 (i (i (i h5 h2)
  h2) h2)) (s 2 (i (i (i h5 h2) h2) h2))))))))

theorem part13 : tree Four.pass direction 28 (L (R (L (R (R (R (L (R (L (L (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan13
  decide +kernel

private def plan14 : Four.Guide :=
  (o (o (o (o (o w2 w2) (o w2 w2)) (o (o w2 w2) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2)
  h2))))) (o (o (o (s 2 (i (i (i h5 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h5 h2)
  h2) h2)) (s 2 (i (i (i h5 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2)
  h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))))) (o (o (o (o (s 2 (i (i (i h4
  h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2)
  h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i h4 h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s
  2 (i (i (i h4 h2) h2) h2))))) (o (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2))) (o
  (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))) (o (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2
  (i (i (i h4 h2) h2) h2))) (o (s 2 (i (i (i h4 h2) h2) h2)) (s 2 (i (i (i h4 h2) h2) h2)))))))

theorem part14 : tree Four.pass direction 27 (L (R (R (L (R (R (R (L (R (L (L (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan14
  decide +kernel

end D4
end Segments.Subdivision
