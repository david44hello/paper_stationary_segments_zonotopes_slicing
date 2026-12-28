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

private def plan663 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part663 : tree Four.pass direction 25 (L (L (R (L (R (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan663
  decide +kernel

private def plan664 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part664 : tree Four.pass direction 25 (R (L (R (L (R (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan664
  decide +kernel

private def plan665 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part665 : tree Four.pass direction 25 (L (R (R (L (R (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan665
  decide +kernel

private def plan666 : Four.Guide :=
  (o (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3))
  (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3
  w3)) (o (o w3 w3) (o w3 w3)))))) (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o
  w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o
  (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3)
  (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))))

theorem part666 : tree Four.pass direction 25 (R (R (R (L (R (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan666
  decide +kernel

private def plan667 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h3) h3) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5)
  h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  (i h5 h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5
  h3))) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i
  (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i (i h5 h3)
  h3))) h3) h3) h3) h3) h3) h3))))))

theorem part667 : tree Four.pass direction 22 (L (L (L (L (L (L (R (R (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan667
  decide +kernel

private def plan668 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 h3)))) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i
  (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 (i
  h5 h3))))) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 (i (i h5 (i (i h5 h3)
  h3)) h3)))) h3) h3) h3) h3) h3) h3)) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) h3) h3) h3) h3) h3) h3))))))

theorem part668 : tree Four.pass direction 21 (L (R (L (L (L (L (L (R (R (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan668
  decide +kernel

private def plan669 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3)) (o (s 3 (i (i (i (i (i
  (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)
  h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i
  h5 h3))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3) h3)
  h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i
  h5 h3))) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 (i (i h5 (i h5 h3)) h3))) h3) h3)
  h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3) h3) h3) h3))
  (s 3 (i (i (i (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3) h3) h3) h3))) (o (s 3
  (i (i (i (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3))) h3) h3) h3) h3) h3) h3)) (o w3
  w3)))))

theorem part669 : tree Four.pass direction 21 (R (R (L (L (L (L (L (R (R (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan669
  decide +kernel

private def plan670 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5
  (i h5 h3)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3)
  h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h3) h3) h3)
  h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3) h3) h3)) (o (s 3 (i
  (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i (i
  h5 h5) h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3)
  h3) h3) h3))))))

theorem part670 : tree Four.pass direction 21 (L (L (R (L (L (L (L (R (R (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan670
  decide +kernel

private def plan671 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h3) h3) h3) h3))
  (o (s 3 (i (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5
  (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3)
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 (i
  (i h5 h3) h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i (i h5 h5)
  h3)) h3) h3)) h3) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3)
  h3)) h3) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h5 h3)
  h3) h3) h3) h3)) h3) h3) h3) h3) h3) h3))) (o (o w3 w3) (o w3 w3)))))

theorem part671 : tree Four.pass direction 21 (R (L (R (L (L (L (L (R (R (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan671
  decide +kernel

end D4
end Segments.Subdivision
