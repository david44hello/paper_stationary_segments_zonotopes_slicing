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

private def plan613 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  h5 (i (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3))
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 (i h5 (i h5 h5))) h3) h3)) h3) h3) h3) h3)
  h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3)) (o (s 3 (i
  (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3))
  h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3)
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3) h3))))))

theorem part613 : tree Four.pass direction 21 (R (R (L (R (R (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan613
  decide +kernel

private def plan614 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i
  (i h5 h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 (i h5 h5)) h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i
  (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5 (i h5 h3))
  h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i (i h5 h5) h3)) h3)
  h3)) h3) h3) h3) h3) h3)) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i
  (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3) h3))))))

theorem part614 : tree Four.pass direction 21 (L (L (R (R (R (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan614
  decide +kernel

private def plan615 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i (i h5 h5) (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i
  (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h5 h3) h3) h3) h3) h3)) h3) h3) h3) h3) h3)) (o (s 3 (i (i (i
  (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) (i (i
  (i h5 h3) h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3)
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3) h3))) (o (s 3 (i
  (i (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i (i (i h5 (i h5 (i h5 (i h5 h5)))) h3) h3) h3) h3) h3) h3))))))

theorem part615 : tree Four.pass direction 21 (R (L (R (R (R (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan615
  decide +kernel

private def plan616 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3)) h3) h3) h3) h3)
  h3)) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i
  (i (i h5 h5) h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i (i h5 h5) h3) h3))
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i
  (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i (i
  h5 h5) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3))
  h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3)) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3)) h3) h3)
  h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i (i h5 h5) h3) h3) h3)) h3) h3) h3) h3)
  h3)) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part616 : tree Four.pass direction 21 (L (R (R (R (R (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan616
  decide +kernel

private def plan617 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i
  (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i
  (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3) h3) h3) h3)) (o w3 w3))) (o (o (s 3 (i
  (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 h5)))) (i (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)
  h3)) h3) h3) h3) h3) h3)) (o w3 w3)) (o (o w3 w3) (o w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (o w3
  w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3)))))

theorem part617 : tree Four.pass direction 21 (R (R (R (R (R (L (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan617
  decide +kernel

private def plan618 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)))) (o (o
  (s 3 (i (i (i (i (i h5 h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))) (o (s 3
  (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3))))) (o
  (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h5))
  h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3))))))

theorem part618 : tree Four.pass direction 22 (L (L (L (L (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan618
  decide +kernel

private def plan619 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 h5) h3) h3)
  h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5
  h5)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i
  (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i
  (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)
  h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5
  (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))))))

theorem part619 : tree Four.pass direction 22 (R (L (L (L (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan619
  decide +kernel

private def plan620 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5
  (i h5 (i h5 h3))) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s
  3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 (i h5
  h3))) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3)
  h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3)) (s 3
  (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3) h3)))
  (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i
  (i h5 (i (i h5 h5) h3)) h3)) h3) h3) h3) h3) h3))))))

theorem part620 : tree Four.pass direction 22 (L (R (L (L (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan620
  decide +kernel

private def plan621 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i h5 h3))
  h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i
  (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3)
  h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i (i (i (i h5
  (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 (i (i h5
  h3) h3))) h3)) h3) h3) h3) h3) h3)))))

theorem part621 : tree Four.pass direction 21 (L (R (R (L (L (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan621
  decide +kernel

private def plan622 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i
  (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h5)
  h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3))) (o
  (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i
  h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3)
  h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3))
  h3)) h3) h3) h3) h3) h3)))) (o (o (s 3 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3)
  h3)) (s 3 (i (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3))) (o (s 3 (i (i (i
  (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h3) h3)) (s 3 (i (i (i (i (i (i h5 (i (i (i h5
  h5) (i (i (i h5 h3) h3) h3)) h3)) h3) h3) h3) h3) h3))))))

theorem part622 : tree Four.pass direction 21 (R (R (R (L (L (R (R (R (L (L (L (L (R (R (L (L (R (L (L (L (L start))))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan622
  decide +kernel

end D4
end Segments.Subdivision
