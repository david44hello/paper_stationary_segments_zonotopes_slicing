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

private def plan413 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3))) (o
  (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3)))) (o (o
  (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h5)) h3) h3) h3))) (o (s 3 (i (i
  (i (i h5 (i h5 (i h5 h5))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3))))) (o (o (o
  (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3)
  h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h3)))
  h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h3))))))

theorem part413 : tree Four.pass direction 24 (L (L (R (L (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan413
  decide +kernel

private def plan414 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3)
  h3))) (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)))) (o
  (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o (s 3 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))))) (o (o (o (s 3 (i (i
  (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 h3))
  h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))))))

theorem part414 : tree Four.pass direction 24 (R (L (R (L (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan414
  decide +kernel

private def plan415 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i h5 h3)))
  h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h5) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i
  (i h5 h3) h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h3)) (s 3 (i (i (i
  (i h5 (i h5 h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5
  h3)) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)) (s 3 (i (i (i
  (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3)
  h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5
  h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h5) h3))
  h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3))))))

theorem part415 : tree Four.pass direction 24 (L (R (R (L (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan415
  decide +kernel

private def plan416 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o
  (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)))) (o (o (s 3 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5
  (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i
  h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3))) (o (s 3 (i (i (i
  (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3))
  h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  (i h5 (i h5 h3)) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3)) (s 3
  (i (i (i (i h5 (i (i h5 (i h5 h3)) h3)) h3) h3) h3))))))

theorem part416 : tree Four.pass direction 24 (R (R (R (L (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan416
  decide +kernel

private def plan417 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i (i h5
  h3) h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i (i (i h5 h5) h3) h3))) h3) h3) h3)) (s 3 (i (i
  (i (i h5 (i (i h5 h5) (i (i (i h5 (i h5 h3)) h3) h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i h5
  (i (i h5 h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3))) (o (s 3 (i
  (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) (i (i
  (i h5 h3) h3) h3))) h3) h3) h3)))))

theorem part417 : tree Four.pass direction 23 (L (L (L (L (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan417
  decide +kernel

private def plan418 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i (i h5 h5) (i (i (i (i h5 (i h5 h5)) h3) h3) h3))) h3) h3) h3)) (s 3 (i
  (i (i (i h5 (i (i h5 (i h5 h5)) (i (i (i (i h5 (i (i h5 h3) h3)) h3) h3) h3))) h3) h3) h3))) (o (o (s 3
  (i (i (i (i h5 (i h5 (i (i (i h5 h5) h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3)
  h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i
  h5 (i (i h5 h5) h3)) h3) h3) h3))))) (o (o (o (s 3 (i (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3) h3))
  (s 3 (i (i (i (i h5 (i h5 (i (i (i h5 h3) h3) h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i h5 (i (i (i
  h5 h5) h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i
  (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3))) (o (s 3
  (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3)
  h3))))))

theorem part418 : tree Four.pass direction 23 (R (L (L (L (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan418
  decide +kernel

private def plan419 : Four.Guide :=
  (o (o (o (s 3 (i (i (i (i h5 (i h5 (i (i (i h5 h3) h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5
  h5) (i (i (i h5 h3) h3) h3))) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) (i (i (i (i h5
  h3) h3) h3) h3))) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) (i (i (i (i (i h5 h3) h3)
  h3) h3) h3))) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 h5) (i (i (i h5 h3) h3) h3))) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) (i (i (i (i h5 h3) h3) h3) h3))) h3) h3) h3))) (o (s 3 (i
  (i (i (i h5 (i (i h5 (i h5 (i h5 (i h5 (i h5 (i h5 h5)))))) h3)) h3) h3) h3)) (o (s 3 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3))))))

theorem part419 : tree Four.pass direction 23 (L (R (L (L (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan419
  decide +kernel

private def plan420 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i h5 h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3)
  h3))) (o (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3)
  h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5
  (i h5 (i h5 (i h5 h5)))) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h5))) h3)) h3)
  h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i h5 h3)))) h3)) h3) h3) h3))))) (o (o (o (s 3 (i (i
  (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3))) (o
  (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i
  h5 h5)))) h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i h5 h3)))) h3)) h3) h3)
  h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 h3))) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5
  (i h5 (i h5 h3))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i (i h5 (i h5 h3)) h3))) h3))
  h3) h3) h3))))))

theorem part420 : tree Four.pass direction 23 (R (R (L (L (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan420
  decide +kernel

private def plan421 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 (i (i h5 h5) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5
  h5))) h3)) h3) h3) h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 h5)) h3)) h3) h3) h3)) (s 3 (i (i (i (i
  h5 (i (i h5 (i h5 (i h5 (i h5 h3)))) h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5
  (i h5 h3)))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i (i h5 h5) h3))) h3)) h3) h3) h3)))
  (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i (i h5 h3) h3)))) h3)) h3) h3) h3)) (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))))) (o (o (o (s 3 (i (i (i (i h5 (i (i h5 (i
  h5 (i h5 h5))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i h5 h3)))) h3)) h3) h3)
  h3))) (o (s 3 (i (i (i (i h5 (i (i h5 (i h5 (i h5 (i h5 h3)))) h3)) h3) h3) h3)) (s 3 (i (i (i (i h5 (i
  (i h5 (i h5 (i h5 (i (i (i h5 h5) h3) h3)))) h3)) h3) h3) h3)))) (o (o (s 3 (i (i (i (i h5 (i (i h5 (i
  h5 (i (i h5 (i h5 (i h5 h5))) h3))) h3)) h3) h3) h3)) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i
  (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3)
  h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))))))

theorem part421 : tree Four.pass direction 23 (L (L (R (L (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan421
  decide +kernel

private def plan422 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i
  (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i h5 h3) h3) h3)
  h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5
  h3) h3) h3) h4))))) (o (o (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))
  (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4)))) (o (o (s 3 (i (i (i (i
  h5 h3) h3) h3) h4)) (s 3 (i (i (i (i h5 h3) h3) h3) h4))) (o (s 3 (i (i (i (i h5 h3) h3) h3) h4)) (s 3
  (i (i (i (i h5 h3) h3) h3) h4))))))

theorem part422 : tree Four.pass direction 22 (L (R (L (R (L (R (R (R (L (R (L (L (R (L (L (R (L (L (L (L start)))))))))))))))))))) = true := by
  apply Four.tree_of_quick plan422
  decide +kernel

end D4
end Segments.Subdivision
