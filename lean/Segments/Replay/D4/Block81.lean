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

private def plan855 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 p)) (o (o w3
  p) (o p p))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o p p))) (o (o (o p p) (o p p)) (o (o p
  p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p)))))) (o (o (o (o (o (o w3 w3) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o
  p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))))

theorem part855 : tree Four.pass direction 27 (L (L (L (R (R (R (R (R (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan855
  decide +kernel

private def plan856 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) p))))) (o (o (o (o (o (o p p) (o p p)) (o
  (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o
  p p))) (o (o (o p p) (o p p)) (o p p)))) (o (o (o (o (o p p) (o p p)) (o (o p p) p)) (o (o p p) (o p
  p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))))

theorem part856 : tree Four.pass direction 27 (R (L (L (R (R (R (R (R (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan856
  decide +kernel

private def plan857 : Four.Guide :=
  (o (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p)
  (o p p)) (o (o p p) p)) (o (o p p) (o p p))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o
  (o (o p p) p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p
  p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) p))))) (o (o (o (o (o (o (o p p) p) (o p p)) (o (o p p)
  (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) p)) (o (o p
  p) (o p p)))) (o (o (o (o (o p p) p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o
  p p))))))

theorem part857 : tree Four.pass direction 28 (R (L (R (R (R (R (R (L (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan857
  decide +kernel

private def plan858 : Four.Guide :=
  (o (o (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o p p))) (o (o (o (o p
  p) p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p
  p)) (o p p)))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o p p))) (o (o (o p
  p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p
  p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p
  p) (o p p)))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p)
  (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))
  (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))))

theorem part858 : tree Four.pass direction 29 (R (R (R (R (R (R (L (L (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan858
  decide +kernel

private def plan859 : Four.Guide :=
  (o (o (o (o p (o (o p p) (o p p))) (o p (o (o p p) (o p p)))) (o (o (o (o p (o (o p p) (o p p))) (o p
  (o (o p p) (o p p)))) (o (o (o (o p w3) (o p w3)) (o (o w3 w3) (o w3 w3))) (o (o (o p w3) (o p w3)) (o
  (o w3 w3) (o w3 w3))))) (o (o (o p (o (o p p) (o p p))) (o (o p p) (o (o p p) (o p w3)))) (o (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))) (o
  (o (o (o p p) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p (o p (o p p)))))) (o (o (o (o
  (o (o p p) (o p p)) (o (o p w3) (o p w3))) (o (o (o p p) (o p p)) (o (o p w3) (o w3 w3)))) (o (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o
  (o (o (o p p) (o p p)) (o (o w3 w3) (o w3 w3))) (o (o (o p p) (o p w3)) (o (o w3 p) (o p p)))) (o (o (o
  (o w3 w3) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))))))

theorem part859 : tree Four.pass direction 30 (L (L (L (L (L (R (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan859
  decide +kernel

private def plan860 : Four.Guide :=
  (o (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3)
  (o w3 w3)) (o (o w3 w3) w3))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o w3 w3)) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) w3)) (o w3 w3))))) (o (o (o (o (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) w3)) (o (o (o w3 w3) w3) (o w3 w3)))
  (o (o (o (o (o p p) w3) w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part860 : tree Four.pass direction 30 (R (L (L (L (L (R (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan860
  decide +kernel

private def plan861 : Four.Guide :=
  (o (o (o (o (o (o p p) (o p p)) (o (o p (o (o p p) (o p p))) (o p (o (o p p) (o p p))))) (o (o (o p p)
  (o p p)) (o (o p (o (o p p) (o p p))) (o p (o (o p p) p))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p)
  (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o w3 w3)) (o (o (o p
  p) (o p p)) w3))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p)
  (o p p)))) (o (o (o (o p p) (o p p)) w3) (o w3 w3))))) (o (o (o (o (o p p) (o p p)) (o (o p (o p p)) (o
  p p))) (o (o p p) (o (o p p) p))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) p)
  (o (o p p) (o p p)))) (o (o w3 w3) (o w3 w3))) (o (o (o p (o (o p p) (o p p))) (o p w3)) (o (o w3 w3)
  (o w3 w3))))))

theorem part861 : tree Four.pass direction 30 (L (R (L (L (L (R (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan861
  decide +kernel

private def plan862 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o p
  p)) (o (o w3 w3) (o w3 w3))))))

theorem part862 : tree Four.pass direction 30 (R (R (L (L (L (R (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan862
  decide +kernel

private def plan863 : Four.Guide :=
  (o (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o w3 w3)) (o (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o w3 (o w3 w3))))) (o (o (o (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) w3) (o (o w3 w3) w3))) (o (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))) (o (o (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 (o (o w3 w3) w3)) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3))))))

theorem part863 : tree Four.pass direction 30 (L (L (R (L (L (R (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan863
  decide +kernel

private def plan864 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part864 : tree Four.pass direction 29 (L (R (L (R (L (L (R (L (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan864
  decide +kernel

end D4
end Segments.Subdivision
