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

private def plan896 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o p
  p) (o (o p p) (o p p))) (o (o p p) (o p p))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p
  p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p)
  (o p p)) (o (o p (o p p)) (o p (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p
  p) p) (o (o p p) p))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o p p)))) (o (o (o (o (o p p) (o
  p p)) (o (o p (o p p)) (o p (o p p)))) (o (o (o p p) (o p p)) (o (o p (o p p)) (o p (o p p))))) (o (o
  (o (o (o p p) (o p p)) (o (o p p) p)) p) (o (o (o (o p p) p) (o (o p p) p)) p)))))

theorem part896 : tree Four.pass direction 32 (L (L (R (R (R (R (L (L (L (L start)))))))))) = true := by
  apply Four.tree_of_quick plan896
  decide +kernel

private def plan897 : Four.Guide :=
  (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o
  (o (o p p) p) (o (o p p) (o p p))))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o (o
  p p) (o p p))) (o (o p p) (o (o p p) (o p p)))))) (o (o (o (o (o (o p p) (o p p)) (o (o p (o p p)) (o p
  (o p p)))) (o (o (o p p) (o p p)) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) p)
  p) p) (o (o p p) p))) (o (o (o (o (o p p) (o p p)) (o (o (o p p) p) (o (o p p) p))) (o (o (o p p) (o p
  p)) (o (o (o p p) p) (o p p)))) (o p p))))

theorem part897 : tree Four.pass direction 32 (R (L (R (R (R (R (L (L (L (L start)))))))))) = true := by
  apply Four.tree_of_quick plan897
  decide +kernel

private def plan898 : Four.Guide :=
  (o (o (o (o (o p p) p) p) p) (o (o p p) p))

theorem part898 : tree Four.pass direction 33 (R (R (R (R (R (L (L (L (L start))))))))) = true := by
  apply Four.tree_of_quick plan898
  decide +kernel

private def plan899 : Four.Guide :=
  (o (o p (o (o p (o p p)) p)) p)

theorem part899 : tree Four.pass direction 37 (L (R (L (L (L start))))) = true := by
  apply Four.tree_of_quick plan899
  decide +kernel

private def plan900 : Four.Guide :=
  (o (o (o (o (o p p) (o w3 w3)) (o p (o w3 w3))) (o (o (o (o (o p p) (o (o p p) p)) (o w3 (o p p))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o (o p p) (o p p))))) (o (o (o p (o p p))
  (o p p)) (o (o (o p p) (o (o p p) (o p p))) (o (o p p) (o (o p p) p)))))) (o (o (o p (o p p)) p) (o (o
  (o (o p p) w3) (o (o p (o p p)) (o p (o p p)))) (o (o w3 w3) (o (o p p) (o p p))))))

theorem part900 : tree Four.pass direction 35 (L (L (R (R (L (L (L start))))))) = true := by
  apply Four.tree_of_quick plan900
  decide +kernel

private def plan901 : Four.Guide :=
  (o (o (o (o (o (o (o (o p (o p p)) (o p (o p p))) (o (o (o p p) (o (o p p) (o p p))) (o (o p p) (o (o p
  p) (o p p))))) (o (o (o p p) (o p p)) (o (o (o p p) (o (o p p) (o p p))) (o (o p p) (o (o p p) (o p
  p)))))) (o (o (o (o (o (o p p) (o p p)) (o p p)) (o (o (o p p) (o p p)) p)) p) (o (o (o (o (o p p) (o p
  p)) p) (o (o (o p p) (o p p)) p)) p))) (o (o (o (o (o p p) (o p p)) (o (o (o p p) (o (o p p) p)) (o (o
  p p) (o p p)))) (o (o (o p p) (o p p)) (o (o p (o p p)) (o p (o p p))))) (o (o (o (o (o p p) p) (o p
  p)) p) (o (o p p) p)))) p) (o (o (o (o (o (o (o p p) (o p p)) (o (o p (o p p)) (o p p))) (o (o (o p p)
  (o p p)) (o (o p p) (o p p)))) (o p p)) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p)
  p) (o (o p p) (o p p)))) p)) p))

theorem part901 : tree Four.pass direction 35 (R (L (R (R (L (L (L start))))))) = true := by
  apply Four.tree_of_quick plan901
  decide +kernel

private def plan902 : Four.Guide :=
  (o (o (o p (o (o (o w3 p) (o (o p p) (o p p))) (o p (o (o p p) (o p p))))) (o p (o (o p (o (o p p) (o p
  p))) (o p (o (o p p) (o p p)))))) (o (o (o (o (o (o (o p p) (o (o p p) (o p p))) (o p p)) p) (o (o (o p
  p) (o p p)) p)) p) (o (o (o (o (o p p) (o p p)) p) (o (o (o p p) (o p p)) p)) p)))

theorem part902 : tree Four.pass direction 36 (R (R (R (L (L (L start)))))) = true := by
  apply Four.tree_of_quick plan902
  decide +kernel

private def plan903 : Four.Guide :=
  (o (o (o (o (o (o (o (o (o (o (o p p) p) (o (o (o (o p p) p) (o (o p p) p)) p)) p) (o (o (o (o (o (o p
  p) (o p p)) (o (o p p) p)) p) (o (o p p) (o p p))) p)) p) (o (o (o (o (o (o p p) p) p) (o p p)) (o (o p
  p) p)) p)) p) (o (o (o (o p p) p) p) p)) p) p)

theorem part903 : tree Four.pass direction 39 (R (L (L start))) = true := by
  apply Four.tree_of_quick plan903
  decide +kernel

private def plan904 : Four.Guide :=
  p

theorem part904 : tree Four.pass direction 40 (R (L start)) = true := by
  apply Four.tree_of_quick plan904
  decide +kernel

private def plan905 : Four.Guide :=
  p

theorem part905 : tree Four.pass direction 41 (R start) = true := by
  apply Four.tree_of_quick plan905
  decide +kernel

end D4
end Segments.Subdivision
