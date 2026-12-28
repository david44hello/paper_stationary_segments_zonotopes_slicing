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

private def plan865 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) w3) (o (o w3 w3) (o w3 w3))) (o w3 w3)) (o (o (o (o w3 w3) (o w3 w3)) (o (o
  w3 w3) (o w3 w3))) (o (o (o w3 w3) w3) (o (o w3 w3) w3)))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o
  w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3))))) (o (o (o w3 (o (o w3 w3) w3)) (o w3 w3)) (o (o (o (o w3 w3) (o p p)) (o (o
  w3 w3) (o p p))) (o w3 (o (o p p) w3))))))

theorem part865 : tree Four.pass direction 29 (R (R (L (R (L (L (R (L (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan865
  decide +kernel

private def plan866 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part866 : tree Four.pass direction 31 (R (R (L (L (R (L (R (L (L (L (L start))))))))))) = true := by
  apply Four.tree_of_quick plan866
  decide +kernel

private def plan867 : Four.Guide :=
  (o (o (o (o (o (o p (o p p)) (o p p)) (o (o (o (o p p) (o p p)) (o (o w3 w3) (o w3 w3))) (o (o (o p p)
  p) (o (o p p) (o p p))))) (o (o (o p p) (o p p)) (o (o (o p p) (o (o p p) (o p p))) (o p (o p p))))) (o
  (o (o (o (o (o w3 p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p
  p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p))
  (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) w3)))))) (o (o (o (o (o p p) (o p p)) (o (o p p)
  (o p p))) (o (o p p) (o (o p p) p))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o p p) (o
  (o p p) (o p p)))) (o (o (o (o p p) w3) w3) (o w3 w3))) (o (o (o p w3) (o p w3)) (o (o w3 w3) (o w3
  w3))))))

theorem part867 : tree Four.pass direction 32 (L (R (L (R (L (R (L (L (L (L start)))))))))) = true := by
  apply Four.tree_of_quick plan867
  decide +kernel

private def plan868 : Four.Guide :=
  (o (o (o (o (o (o (o (o p p) (o p p)) (o (o p w3) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p)))) (o (o (o (o w3 w3) (o p w3)) (o (o w3 w3) (o w3 w3))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) w3)) (o w3 w3)) (o (o (o (o p p) w3) (o (o p p) w3)) (o
  w3 w3)))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o p p)) (o (o
  w3 w3) (o p p)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 p) (o p p)) (o (o
  p p) (o p p))))) (o (o (o (o (o p p) w3) (o (o p p) w3)) (o w3 w3)) (o (o (o (o p p) (o p p)) (o (o p
  p) (o p p))) (o w3 (o w3 w3)))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3
  w3) (o p p)) (o (o w3 p) (o p p)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 p))) (o (o (o p p)
  (o p p)) (o (o p p) (o p p))))))

theorem part868 : tree Four.pass direction 32 (R (R (L (R (L (R (L (L (L (L start)))))))))) = true := by
  apply Four.tree_of_quick plan868
  decide +kernel

private def plan869 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 (o w3 w3)) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3)
  (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part869 : tree Four.pass direction 28 (L (L (L (L (L (L (R (R (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan869
  decide +kernel

private def plan870 : Four.Guide :=
  (o (o (o (o (o (o (o (o w3 w3) w3) (o (o w3 w3) (o p p))) (o w3 (o (o p p) w3))) (o (o (o (o w3 w3) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 (o (o p p) w3)) (o w3 w3)))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p)
  (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o
  (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o w3 (o (o p p) w3))) (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))))) (o (o (o (o (o w3
  w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 (o (o p p) w3)) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))))))

theorem part870 : tree Four.pass direction 28 (R (L (L (L (L (L (R (R (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan870
  decide +kernel

private def plan871 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 p)) (o (o w3
  w3) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o
  p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))))
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 p) (o p p)) (o (o p p) (o p
  p)))) (o (o (o (o w3 w3) (o w3 p)) (o (o w3 w3) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))
  (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))))

theorem part871 : tree Four.pass direction 29 (R (L (L (L (L (R (R (L (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan871
  decide +kernel

private def plan872 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o p p) (o p
  p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p
  p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p
  p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o
  (o p p) (o p p)) (o (o p p) (o p p)))))))

theorem part872 : tree Four.pass direction 27 (L (L (L (R (L (L (L (R (R (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan872
  decide +kernel

private def plan873 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o w3 w3) (o (o p p) (o p p)))) (o (o (o (o
  p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o p p)))) (o (o (o w3 w3) (o w3 w3)) (o (o (o p p)
  (o p p)) (o w3 (o p p))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) p)) (o (o p p) (o p p))) (o (o (o
  p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o p p)) (o (o (o p p) p) (o p p)))))

theorem part873 : tree Four.pass direction 27 (R (L (L (R (L (L (L (R (R (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan873
  decide +kernel

private def plan874 : Four.Guide :=
  (o (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o p p))) (o (o (o (o p p) (o p p)) (o (o p
  p) p)) (o (o p p) (o p p))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p
  p)) (o (o p p) p))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o p p)))) (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) p))))) (o (o (o (o (o (o p p)
  (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p)))) (o (o (o (o (o p p) p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p))))))

theorem part874 : tree Four.pass direction 28 (R (L (R (L (L (L (R (R (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan874
  decide +kernel

private def plan875 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o p p) (o p
  p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p
  p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p
  p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o
  (o p p) (o p p)) (o (o p p) (o p p)))))))

theorem part875 : tree Four.pass direction 29 (R (R (L (L (L (R (R (L (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan875
  decide +kernel

end D4
end Segments.Subdivision
