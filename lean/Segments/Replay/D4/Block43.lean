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

private def plan458 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o
  (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5
  (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3
  (i (i (i (i h5 (i h5 h3)) h3) h3) h3))))))

theorem part458 : tree Four.pass direction 24 (L (L (L (L (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan458
  decide +kernel

private def plan459 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o
  (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5
  h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s
  3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s
  3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i (i
  (i h5 h3) h3) h3) h3))))))

theorem part459 : tree Four.pass direction 24 (R (L (L (L (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan459
  decide +kernel

private def plan460 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o
  (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3)
  h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) h3))
  h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h3)
  h3)) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3)) (s 3 (i (i (i
  (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3)
  h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5
  (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i
  h5 (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3))))))

theorem part460 : tree Four.pass direction 24 (L (R (L (L (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan460
  decide +kernel

private def plan461 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h3) h3))
  h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h3)
  h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i
  h5 h3) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  (i h5 h3) h3)) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i
  (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i (i h5 (i h5 h3)) h3) h3))
  h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 (i (i (i h5 h3) h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i (i h5 h3) h3) h3)) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) (i (i (i (i
  h5 h3) h3) h3) h3)) h3) h3) h3))))))

theorem part461 : tree Four.pass direction 24 (R (R (L (L (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan461
  decide +kernel

private def plan462 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part462 : tree Four.pass direction 24 (L (L (R (L (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan462
  decide +kernel

private def plan463 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part463 : tree Four.pass direction 24 (R (L (R (L (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan463
  decide +kernel

private def plan464 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i h5 h5) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  h5 (i h5 (i h5 h5))) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3))))))

theorem part464 : tree Four.pass direction 24 (L (R (R (L (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan464
  decide +kernel

private def plan465 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3
  (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3)))) (o (o (s 3
  (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i
  (i h5 (i h5 h5)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3))))) (o (o (o (s 3
  (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5
  (i h5 h3)) h3) h3) h3) h3))))))

theorem part465 : tree Four.pass direction 24 (R (R (R (L (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan465
  decide +kernel

private def plan466 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3)) h3) h3) h3)) (s 3 (i (i (i
  (i h5 (i (i (i h5 (i h5 (i h5 h5))) h3) h3)) h3) h3) h3))) (o (o (s 3 (i (i (i (i h5 (i (i h5 (i (i h5
  h3) h3)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3))) (o (s 3 (i
  (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3)))))
  (o (o (s 3 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 (i h5 h3))) h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i
  (i h5 h5) (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3)) h3) h3) h3))) (o (o (s 3 (i (i (i (i h5 (i (i
  (i h5 h5) h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i (i h5 (i h5 (i h5 h5))) h3) h3)) h3) h3)
  h3))) (o (s 3 (i (i (i (i h5 (i (i (i h5 (i h5 h5)) h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) (i
  (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h3))))))

theorem part466 : tree Four.pass direction 23 (L (L (L (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan466
  decide +kernel

private def plan467 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3)) (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (s 3 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 (i h5 (i h5
  h3)))) h3) h3)) h3) h3) h3)) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3)
  h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i
  (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3)
  h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i
  h5 h3) h3) h3) h3))))))

theorem part467 : tree Four.pass direction 22 (L (R (L (L (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan467
  decide +kernel

private def plan468 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3)) h3) h3) h3)) (o (s 3
  (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (s 3 (i (i (i (i (i h5 h5) (i
  (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3)) h3) h3) h3)) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3))
  (s 3 (i (i (i (i h5 h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i
  h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5
  h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part468 : tree Four.pass direction 22 (R (R (L (L (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan468
  decide +kernel

end D4
end Segments.Subdivision
