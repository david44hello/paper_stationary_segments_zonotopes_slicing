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

private def plan845 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o p p)) (o (o w3 p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p)
  (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o
  p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o
  p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o
  (o (o p p) (o p p)) (o (o p p) (o p p)))))))

theorem part845 : tree Four.pass direction 25 (L (R (R (L (L (L (R (R (R (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan845
  decide +kernel

private def plan846 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o
  (o p p) (o p p)) (o (o p p) p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o
  (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o p p))) (o (o (o (o p p) p) (o p
  p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) p)) (o (o (o p p) (o p p)) (o p p)))))

theorem part846 : tree Four.pass direction 25 (R (R (R (L (L (L (R (R (R (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan846
  decide +kernel

private def plan847 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 p)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o w3 (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o w3
  (o w3 p))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 p))) (o (o (o w3 p) (o p p)) (o (o p
  p) (o p p)))) (o (o (o (o w3 p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p)))))))

theorem part847 : tree Four.pass direction 25 (L (L (L (R (L (L (R (R (R (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan847
  decide +kernel

private def plan848 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 p))) (o (o (o w3 p) (o p p)) (o (o p p) (o p
  p)))) (o (o (o (o w3 p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o
  p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o p
  p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p))
  (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p
  p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p
  p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))))

theorem part848 : tree Four.pass direction 25 (R (L (L (R (L (L (R (R (R (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan848
  decide +kernel

private def plan849 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (o (o p p) (o p p)) (o w3 w3)) (o
  (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o w3 w3) (o (o w3 (o p p)) w3)))) (o (o (o (o w3 w3) (o
  w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p)
  (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p
  p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) p))) (o (o (o (o p p) (o p p)) (o p p)) (o
  (o p p) (o p p))))) (o (o (o (o (o w3 (o p p)) w3) (o (o (o p p) p) (o p p))) (o (o w3 w3) (o w3 w3)))
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o p p))))))

theorem part849 : tree Four.pass direction 26 (R (L (R (L (L (R (R (R (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan849
  decide +kernel

private def plan850 : Four.Guide :=
  (o (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o p p))) (o (o (o (o p p) p) (o (o p p) p))
  (o (o p p) (o p p))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o
  (o p p) p))) (o (o (o (o p p) (o p p)) (o (o p p) p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p))
  (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o p p))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p
  p))) (o (o (o p p) (o p p)) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))))

theorem part850 : tree Four.pass direction 26 (L (R (R (L (L (R (R (R (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan850
  decide +kernel

private def plan851 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o p p))) (o (o (o p p)
  (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o
  (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p)
  (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p))))))

theorem part851 : tree Four.pass direction 26 (R (R (R (L (L (R (R (R (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan851
  decide +kernel

private def plan852 : Four.Guide :=
  (o (o (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) p))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p)
  (o p p))) (o (o (o p p) (o p p)) (o p p)))) (o (o (o (o (o (o p p) p) (o p p)) (o (o p p) (o p p))) (o
  (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) p) (o p p)) (o (o p p) (o p p))))) (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p)
  (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o (o p p)
  (o p p)) (o p p)) (o (o (o p p) p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p
  p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p
  p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p
  p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))))

theorem part852 : tree Four.pass direction 27 (L (L (R (L (R (R (R (R (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan852
  decide +kernel

private def plan853 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o (o p p) p))))) (o (o (o (o (o (o p p) (o p p)) (o (o p
  p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p
  p))) (o (o (o p p) (o p p)) (o (o p p) p)))) (o (o (o (o (o p p) (o p p)) (o (o p p) p)) (o (o p p) (o
  p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))))

theorem part853 : tree Four.pass direction 27 (R (L (R (L (R (R (R (R (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan853
  decide +kernel

private def plan854 : Four.Guide :=
  (o (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p)
  (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o
  p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o
  p p))) (o (o (o p p) p) (o p p))) (o (o (o (o p p) p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o p p) (o p p))) (o (o (o (o p p) p) (o p p)) (o (o p p)
  (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) p)) (o (o (o p p) p) (o p p)))) (o (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p))))))

theorem part854 : tree Four.pass direction 28 (R (R (L (R (R (R (R (L (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan854
  decide +kernel

end D4
end Segments.Subdivision
