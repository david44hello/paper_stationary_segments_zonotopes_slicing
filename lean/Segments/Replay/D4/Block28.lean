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

private def plan301 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i h5
  h3) h3)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i
  h5 h3) h3)) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h4)) (s 2 (i
  (i (i (i (i h5 (i (i (i h5 h5) h3) h3)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 (i (i (i h5 h3) h3)
  h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3))))) (o (o
  (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4))))
  (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 (i h5 h5)) (i (i (i
  (i h5 h3) h3) h3) h3)) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h3))
  (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3))))))

theorem part301 : tree Four.pass direction 24 (R (L (L (L (R (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan301
  decide +kernel

private def plan302 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3)
  h4))) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3)
  h3) h4)))) (o (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) h3)
  h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i
  h5 (i h5 h3)) h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)) (s
  2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3)
  h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i (i h5
  h3) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3))))))

theorem part302 : tree Four.pass direction 24 (L (R (L (L (R (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan302
  decide +kernel

private def plan303 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i (i h5 (i h5 h5)) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 (i h5
  (i h5 h5))) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h4)) (s 2 (i
  (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 h3)))
  h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3)
  h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i
  (i h5 (i h5 h3)) h3) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i h5 h3) h3) h3) h3) h3) h3)) (s 2 (i (i
  (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3) h3) h3))) (o (s 2 (i (i
  (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i (i h5 h3) h3)) h3)
  h3) h3) h3) h3))))))

theorem part303 : tree Four.pass direction 24 (R (R (L (L (R (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan303
  decide +kernel

private def plan304 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i h5 (i (i (i h5 (i h5 h5)) h3) h3)) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i
  h5 h5) (i (i (i h5 (i h5 (i h5 (i (i h5 h3) h3)))) h3) h3)) h3) h3) h3) h3))) (o (s 2 (i (i (i (i (i (i
  h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h3)) (o (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 (i (i (i h5 h3) h3) h3)) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i
  (i h5 (i (i h5 h3) h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 (i (i h5 (i (i h5 h3) h3)) h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 (i (i (i
  h5 h5) h3) h3)) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i h5 (i (i (i h5 (i h5 h5)) h3) h3)) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h4))) (o (s 2 (i (i (i (i
  (i (i h5 h5) (i (i (i h5 (i h5 (i h5 h3))) h3) h3)) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) (i
  (i (i h5 (i (i h5 h3) h3)) h3) h3)) h3) h3) h3) h3))))))

theorem part304 : tree Four.pass direction 23 (L (L (L (R (L (R (R (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan304
  decide +kernel

private def plan305 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3) h3) h3)) (o (s 2
  (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 h5) (i (i
  (i h5 h3) h3) h3)) h3) h3) h3) h4)))) (o (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 (i h5 h3))))) h3)
  h3) h3) h3) h3)) (o (s 2 (i (i (i (i (i (i h5 h5) h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i (i h5 (i h5
  h5)) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 h5) (i (i (i h5 h3) h3) h3)) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i (i h5 h5) (i (i (i (i h5 h3) h3) h3) h3)) h3) h3) h3) h3))) (o (s 2 (i (i
  (i (i (i (i h5 h5) (i (i (i (i h5 (i h5 h5)) h3) h3) h3)) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i
  h5 h5)) (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3)) h3) h3) h3) h3)))) (o (o (s 2 (i (i (i (i (i (i
  h5 (i h5 h5)) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3))) (o
  (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h5 h3) h3) h3) h3) h3)) h3) h3) h3) h3)) (s
  2 (i (i (i (i (i (i h5 (i h5 (i h5 (i h5 (i h5 (i h5 (i h5 h3))))))) h3) h3) h3) h3) h3))))))

theorem part305 : tree Four.pass direction 23 (R (L (L (R (L (R (R (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan305
  decide +kernel

private def plan306 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part306 : tree Four.pass direction 22 (L (L (R (L (R (L (R (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan306
  decide +kernel

private def plan307 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o
  (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i
  h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5
  h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3)
  h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4))))))

theorem part307 : tree Four.pass direction 22 (R (L (R (L (R (L (R (R (R (L (R (R (L (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan307
  decide +kernel

private def plan308 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))
  (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2
  (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i
  (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o w3 w3) (o w3 w3)) (o
  (o w3 (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o w3 w3)))) (o (o (o (o (s 2 (i (i (i (i (i h5 h3)
  h3) h3) h3) h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3)
  h4)) (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s
  2 (i (i (i (i (i h5 h3) h3) h3) h3) h4))) (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i
  (i (i h5 h3) h3) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i (i
  (i h5 h3) h3) h3) h3) h4))) (o w3 w3)) (o (o (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)) (s 2 (i (i (i
  (i (i h5 h3) h3) h3) h3) h4))) (o w3 (s 2 (i (i (i (i (i h5 h3) h3) h3) h3) h4)))))))

theorem part308 : tree Four.pass direction 23 (R (R (L (R (L (R (R (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan308
  decide +kernel

private def plan309 : Four.Guide :=
  (o (o (o (s 2 (i (i (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h3) h3) h3)) (o (s 2 (i (i (i (i (i
  (i h5 (i h5 (i h5 h5))) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)
  h3) h3)))) (o (s 2 (i (i (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 (i (i h5 h3) h3)) h3) h3))) h3) h3)
  h3) h3) h3)) (o (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i
  h5 (i h5 (i (i h5 h5) h3))) h3) h3) h3) h3) h3))))) (o (o (o (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 (i
  h5 h3)))) h3) h3) h3) h3) h3)) (s 2 (i (i (i (i (i (i h5 (i h5 (i h5 (i (i h5 h3) h3)))) h3) h3) h3)
  h3) h3))) (o (o w3 w3) (o w3 w3))) (o (o (s 2 (i (i (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h3)
  h3) h3)) (s 2 (i (i (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3) h3) h3))) (o (o w3 w3) (o w3
  w3)))))

theorem part309 : tree Four.pass direction 23 (L (L (R (R (L (R (R (R (L (R (R (L (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan309
  decide +kernel

end D4
end Segments.Subdivision
