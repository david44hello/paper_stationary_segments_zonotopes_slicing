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

private def plan885 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (o (o w3 w3) (o w3 w3)) (o w3 (o
  w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o w3 w3) (o (o w3 (o w3 w3)) w3))))
  (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))))) (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 p))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 p)))) (o (o (o (o w3 w3) (o w3 p)) (o (o p p) (o p p))) (o (o (o p p)
  (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o w3 (o w3 p)) w3) (o (o (o p p) (o p p)) (o (o p p) (o p
  p)))) (o (o w3 w3) (o (o w3 (o p p)) w3))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p
  p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p))
  (o (o p p) (o p p))))))))

theorem part885 : tree Four.pass direction 30 (L (L (L (R (L (L (R (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan885
  decide +kernel

private def plan886 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o w3 (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 p))))) (o (o (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (o w3 (o p p)) w3) (o (o (o p p) (o p p)) (o p
  p))) (o (o w3 w3) (o (o p p) w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 p) (o p p))) (o (o (o w3 w3)
  (o w3 p)) (o (o p p) (o p p))))))

theorem part886 : tree Four.pass direction 30 (R (L (L (R (L (L (R (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan886
  decide +kernel

private def plan887 : Four.Guide :=
  (o (o (o (o (o (o (o (o p p) w3) (o (o p p) p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p)
  (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))
  (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o
  p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p
  p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o p p)))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p
  p))) (o (o (o p p) (o p p)) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))))

theorem part887 : tree Four.pass direction 29 (L (L (R (L (R (L (L (R (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan887
  decide +kernel

private def plan888 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o p p)))) (o (o (o (o (o p p) (o p
  p)) (o (o p p) p)) (o (o (o p p) p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o p p)))))

theorem part888 : tree Four.pass direction 29 (R (L (R (L (R (L (L (R (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan888
  decide +kernel

private def plan889 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) p))) (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p)
  (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o (o p p) p) (o p p)) (o (o p p)
  (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p)))
  (o (o (o p p) (o p p)) (o (o p p) (o p p))))))

theorem part889 : tree Four.pass direction 30 (R (R (L (R (L (L (R (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan889
  decide +kernel

private def plan890 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o (o w3 (o p p)) w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (o (o p p) (o p p))
  (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o w3 (o p p)) (o w3 (o p p)))
  (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))
  (o (o (o (o w3 p) w3) (o (o p p) (o p p))) (o (o w3 w3) (o (o p p) (o p p)))))) (o (o (o (o (o (o (o p
  p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p))
  (o (o p p) p)) (o (o (o p p) (o p p)) (o p p)))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o
  (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o
  p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p
  p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))))

theorem part890 : tree Four.pass direction 32 (R (R (L (L (R (R (L (L (L (L start)))))))))) = true := by
  apply Four.tree_of_quick plan890
  decide +kernel

private def plan891 : Four.Guide :=
  (o (o (o (o (o w3 (o w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o w3 w3) (o
  (o w3 (o w3 w3)) (o w3 w3)))) (o (o (o (o (o (o (o w3 p) (o w3 p)) (o w3 (o p p))) (o (o (o w3 p) (o (o
  p p) p)) (o (o p p) (o p p)))) (o (o (o w3 (o p p)) (o w3 w3)) (o (o (o p p) (o p p)) (o (o p p) (o p
  p))))) (o (o (o (o (o (o p p) p) (o (o p p) p)) (o (o p p) (o p p))) (o (o (o (o p p) (o p p)) (o (o p
  p) (o p p))) (o (o p p) (o (o p p) p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p)
  (o p p)) (o (o p p) (o p p)))))) (o (o (o (o w3 w3) (o (o p (o p p)) (o p p))) (o (o w3 w3) (o (o p p)
  (o p p)))) (o (o (o (o (o p p) (o p p)) (o p p)) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o
  p p) (o p p)) (o (o p (o p p)) (o p p)))))))

theorem part891 : tree Four.pass direction 34 (R (L (R (R (L (L (L (L start)))))))) = true := by
  apply Four.tree_of_quick plan891
  decide +kernel

private def plan892 : Four.Guide :=
  (o (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) p))) (o (o
  (o (o p p) (o p p)) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o
  (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p)
  (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o
  (o p p) (o p p)))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o
  p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))))

theorem part892 : tree Four.pass direction 31 (L (L (L (L (R (R (R (L (L (L (L start))))))))))) = true := by
  apply Four.tree_of_quick plan892
  decide +kernel

private def plan893 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o p p) (o p
  p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p
  p) p)) (o (o (o p p) (o p p)) (o p p)))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p
  p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o p (o p p))) (o (o (o p p) (o p p)) (o (o
  p p) (o p p)))))))

theorem part893 : tree Four.pass direction 31 (R (L (L (L (R (R (R (L (L (L (L start))))))))))) = true := by
  apply Four.tree_of_quick plan893
  decide +kernel

private def plan894 : Four.Guide :=
  (o (o (o (o (o (o (o (o p p) (o p p)) (o p p)) (o (o (o p p) (o p p)) (o p p))) (o (o (o p p) (o p p))
  (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p)
  (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o
  (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o
  (o p p) (o p p)) (o (o p (o p p)) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o
  p p)) (o (o p (o p p)) (o (o p p) (o p p)))) (o (o (o p (o p p)) (o p (o p p))) (o (o (o p p) (o p p))
  (o (o p p) p)))))))

theorem part894 : tree Four.pass direction 32 (R (L (L (R (R (R (L (L (L (L start)))))))))) = true := by
  apply Four.tree_of_quick plan894
  decide +kernel

private def plan895 : Four.Guide :=
  (o (o (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) p)))) (o (o (o p
  p) p) (o (o p p) p))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o (o p p)
  p))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o p p))) (o p p))) (o (o (o p p) p) p)) (o (o (o
  (o (o (o (o (o p p) (o p p)) (o (o p p) p)) (o p p)) (o (o (o p p) (o (o p p) p)) p)) (o p p)) (o (o (o
  (o p p) p) (o p p)) p)) (o p p)))

theorem part895 : tree Four.pass direction 33 (R (L (R (R (R (L (L (L (L start))))))))) = true := by
  apply Four.tree_of_quick plan895
  decide +kernel

end D4
end Segments.Subdivision
