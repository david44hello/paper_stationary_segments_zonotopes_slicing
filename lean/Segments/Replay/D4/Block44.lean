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

private def plan469 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i h5 h5) (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3)) h3) h3) h3))
  (s 3 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) h3) h3) h3))) (o (o (s
  3 (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) (i (i
  (i h5 (i (i h5 h3) h3)) h3) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3))
  h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) (i (i (i (i h5 h5) h3) h3) h3)) h3) h3) h3))))) (o (o (s 3 (i
  (i (i (i (i h5 (i h5 h5)) (i (i (i (i (i h5 h5) h3) h3) h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i
  h5 (i h5 h5))) (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) h3) h3) h3))) (o (o (s 3 (i (i (i
  (i (i h5 h5) (i (i (i (i h5 h5) h3) h3) h3)) h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i
  h5 h3) h3) h3) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3))
  h3) h3) h3)) (s 3 (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i (i h5 h3) h3) h3) h3) h3)) h3) h3) h3))))))

theorem part469 : tree Four.pass direction 23 (L (R (L (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan469
  decide +kernel

private def plan470 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i h5 h5) (i (i (i (i h5 (i h5 h5)) h3) h3) h3)) h3) h3) h3)) (o (s 3 (i (i
  (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (s 3 (i (i (i (i (i h5 (i h5 h5))
  (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3)) h3) h3) h3)) (o (s 3 (i (i (i (i h5 h3) h3)
  h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i
  (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i
  (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part470 : tree Four.pass direction 22 (L (R (R (L (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan470
  decide +kernel

private def plan471 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3)
  h3) h3)) h3) h3) h3)) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5
  h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3))
  (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3)
  h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3
  (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))))))

theorem part471 : tree Four.pass direction 22 (R (R (R (L (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan471
  decide +kernel

private def plan472 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3
  (i (i (i (i h5 h3) h3) h3) h3))))))

theorem part472 : tree Four.pass direction 22 (L (L (L (R (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan472
  decide +kernel

private def plan473 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5
  h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))) (o (o (s 3 (i (i
  (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))))))

theorem part473 : tree Four.pass direction 22 (R (L (L (R (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan473
  decide +kernel

private def plan474 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i
  h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s
  3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3))))))

theorem part474 : tree Four.pass direction 22 (L (R (L (R (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan474
  decide +kernel

private def plan475 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part475 : tree Four.pass direction 22 (R (R (L (R (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan475
  decide +kernel

private def plan476 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h3)) (s 3 (i (i (i (i h5 h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i h5 h5) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5)
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3)
  h3) h3))) (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3))))))

theorem part476 : tree Four.pass direction 22 (L (L (R (R (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan476
  decide +kernel

private def plan477 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part477 : tree Four.pass direction 22 (R (L (R (R (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan477
  decide +kernel

private def plan478 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h5) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part478 : tree Four.pass direction 22 (L (R (R (R (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan478
  decide +kernel

private def plan479 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i h5
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i h5 h3) h3) h3) h3) h3))))))

theorem part479 : tree Four.pass direction 22 (R (R (R (R (L (R (L (R (R (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan479
  decide +kernel

end D4
end Segments.Subdivision
