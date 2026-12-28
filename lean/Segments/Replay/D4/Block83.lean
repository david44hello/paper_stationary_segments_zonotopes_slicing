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

private def plan876 : Four.Guide :=
  (o (o (o (o (o (o w3 (o (o p p) w3)) (o w3 w3)) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o w3 (o
  (o p p) w3)))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o (o (o p p) (o p p)) (o
  (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o
  p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o w3 (o (o p p) w3)) (o w3 w3)) (o (o (o (o
  p p) (o p p)) (o (o p p) (o p p))) (o (o w3 w3) (o (o p p) (o p p))))))) (o (o (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3)
  (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))))

theorem part876 : tree Four.pass direction 30 (L (R (L (L (R (R (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan876
  decide +kernel

private def plan877 : Four.Guide :=
  (o (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) p))) (o (o (o (o p p) (o p
  p)) (o (o p p) (o p p))) (o (o (o p p) p) (o p p))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p
  p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o
  (o p p) p) (o p p)))) (o (o (o (o (o p p) p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o
  p p) (o p p)))))) (o (o (o (o (o (o p p) (o p p)) (o w3 (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o
  p p)))) (o (o (o w3 w3) (o p p)) (o (o w3 p) (o p p)))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p
  p))) (o (o (o p p) (o p p)) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))))

theorem part877 : tree Four.pass direction 30 (R (R (L (L (R (R (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan877
  decide +kernel

private def plan878 : Four.Guide :=
  (o (o (o (o (o (o (o (o (o p p) p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p)))) (o (o (o (o p p) (o p p)) (o p p)) (o (o p p) (o p p)))) (o (o (o (o (o p p) (o p p)) (o p p)) (o
  (o (o p p) p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o
  (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o
  p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p
  p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o
  (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p)
  (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o
  (o p p) (o p p)))))))

theorem part878 : tree Four.pass direction 29 (L (L (L (R (L (R (R (L (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan878
  decide +kernel

private def plan879 : Four.Guide :=
  (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o
  (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) p))))) (o (o (o (o (o (o p p) (o p p)) (o
  (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o
  p p))) (o (o (o p p) p) (o p p)))) (o (o (o (o (o p p) (o p p)) (o p p)) (o (o p p) (o p p))) (o (o (o
  p p) (o p p)) (o (o p p) (o p p))))))

theorem part879 : tree Four.pass direction 29 (R (L (L (R (L (R (R (L (R (L (L (L (L start))))))))))))) = true := by
  apply Four.tree_of_quick plan879
  decide +kernel

private def plan880 : Four.Guide :=
  (o (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p)
  (o p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o p p))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p)
  (o p p))) (o (o (o p p) (o p p)) (o (o p p) p))) (o (o (o (o p p) (o p p)) (o p p)) (o (o p p) (o p
  p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o
  (o (o (o (o (o (o p p) p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o
  (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o p p)))) (o (o (o (o (o p p) (o p
  p)) (o (o p p) p)) (o (o (o p p) p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))))

theorem part880 : tree Four.pass direction 30 (R (L (R (L (R (R (L (R (L (L (L (L start)))))))))))) = true := by
  apply Four.tree_of_quick plan880
  decide +kernel

private def plan881 : Four.Guide :=
  (o (o (o (o (o (o (o (o (o p p) p) (o (o p p) p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p
  p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o p p)))) (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) p))) (o (o (o (o p p) p) (o
  p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p))
  (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p)
  (o p p)))))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o
  p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o
  p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))))

theorem part881 : tree Four.pass direction 31 (R (R (L (R (R (L (R (L (L (L (L start))))))))))) = true := by
  apply Four.tree_of_quick plan881
  decide +kernel

private def plan882 : Four.Guide :=
  (o (o (o (o (o (o (o (o w3 w3) (o w3 p)) (o (o w3 w3) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p
  p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) w3) (o (o p p) (o p p)))) (o (o (o (o p p)
  (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))))) (o (o (o (o (o (o p p) (o
  p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o
  p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) (o
  p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o
  (o (o p p) (o p p)) (o (o p p) (o p p))))))) (o (o (o (o (o w3 w3) (o p p)) (o (o (o (o p p) p) (o (o p
  p) p)) (o p p))) (o (o (o p p) p) p)) (o (o (o (o (o (o p p) p) p) (o p p)) (o (o p p) p)) (o p p))))

theorem part882 : tree Four.pass direction 32 (L (R (R (R (L (R (L (L (L (L start)))))))))) = true := by
  apply Four.tree_of_quick plan882
  decide +kernel

private def plan883 : Four.Guide :=
  (o (o (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))
  (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o (o p p) (o p p))))) (o (o (o
  (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) p) (o (o p p) p))) (o (o (o (o p p) (o p p)) (o
  (o p p) (o p p))) (o (o p p) p)))) (o (o (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p)
  (o p p)) (o (o p p) (o p p)))) (o (o (o (o p p) (o p p)) (o (o p p) (o p p))) (o (o (o p p) (o p p)) (o
  (o p p) (o p p))))) (o (o (o (o (o p p) (o p p)) (o (o p p) p)) (o p p)) (o (o (o (o p p) p) (o (o p p)
  p)) (o p p))))) (o (o (o (o (o p p) p) p) (o p p)) (o (o p p) p)))

theorem part883 : tree Four.pass direction 32 (R (R (R (R (L (R (L (L (L (L start)))))))))) = true := by
  apply Four.tree_of_quick plan883
  decide +kernel

private def plan884 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o w3 w3) w3) (o (o (o w3 w3) (o w3 w3)) (o w3 (o w3 w3))))) (o (o (o (o (o (o w3 (o
  w3 w3)) w3) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o w3 w3) (o w3 w3))) (o (o (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o
  (o (o (o w3 w3) (o w3 w3)) (o w3 w3)) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o (o w3 (o w3 w3)) w3)) (o (o w3 w3) (o
  w3 w3)))))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (o w3 (o w3 w3)) w3) (o (o
  (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o w3 w3) (o (o w3 (o w3 w3)) (o w3 (o w3 w3)))))))

theorem part884 : tree Four.pass direction 33 (L (L (L (R (R (L (L (L (L start))))))))) = true := by
  apply Four.tree_of_quick plan884
  decide +kernel

end D4
end Segments.Subdivision
