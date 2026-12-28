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

private def plan351 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4)
  h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))
  (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))))) (o (o (o (s 3 (i (i (i h5 h4) h4)
  h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 (i h4 h4)) h4) h4)) (s 3 (i (i (i h5 (i h4 h4))
  h4) h4)))) (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 (i h4 h4)) h4) h4))) (o (s 3 (i (i (i
  h5 (i h4 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4)))))) (o (o (o (o (s 3 (i (i (i h5 h4) h4)
  h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o
  (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3
  (i (i (i h5 h3) h4) h4))))) (o (o (o (s 3 (i (i (i h5 (i h4 h4)) h4) h4)) (s 3 (i (i (i h5 (i h4 h4))
  h4) h4))) (o (s 3 (i (i (i h5 (i h5 h4)) h4) h4)) (s 3 (i (i (i h5 (i h5 h4)) h4) h4)))) (o (o (s 3 (i
  (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4))) (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5
  h3) h4) h4)))))))

theorem part351 : tree Four.pass direction 25 (R (L (R (R (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan351
  decide +kernel

private def plan352 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4)
  h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))
  (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))))) (o (o (o (s 3 (i (i (i h5 h4) h4)
  h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o
  (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3
  (i (i (i h5 h4) h4) h4)))))) (o (o (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))
  (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4)))) (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s
  3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))))) (o (o (o
  (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i
  (i (i h5 h3) h4) h4)))) (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h4) h4) h4))) (o (s 3 (i
  (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4)))))))

theorem part352 : tree Four.pass direction 25 (L (R (R (R (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan352
  decide +kernel

private def plan353 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h4) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4))) (o (s 3 (i (i (i h5 h3) h4)
  h4)) (s 3 (i (i (i h5 h3) h4) h4)))) (o (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4)))
  (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4))))) (o (o (o (s 3 (i (i (i h5 h3) h4)
  h4)) (s 3 (i (i (i h5 h3) h4) h4))) (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4)))) (o
  (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4))) (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3
  (i (i (i h5 h3) h4) h4)))))) (o (o (o (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4)))
  (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4)))) (o (o (s 3 (i (i (i h5 h3) h4) h4)) (s
  3 (i (i (i h5 h3) h4) h4))) (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4))))) (o (o (o
  (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4))) (o (s 3 (i (i (i h5 h3) h3) h4)) (s 3 (i
  (i (i h5 h3) h3) h4)))) (o (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h3) h4))) (o (s 3 (i
  (i (i h5 h3) h3) h4)) (s 3 (i (i (i h5 h3) h3) h4)))))))

theorem part353 : tree Four.pass direction 25 (R (R (R (R (R (L (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan353
  decide +kernel

private def plan354 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5
  h4) h4)))) (o (o (s 3 (i (i h4 h4) h4)) (s 3 (i (i h4 h4) h4))) (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5
  h4) h4))))) (o (o (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h4) h4))) (o (s 3 (i (i h5 h3) h4)) (s 3 (i
  (i h5 h3) h3)))) (o (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h3) h3))) (o (s 3 (i (i h5 h3) h3)) (s 3 (i
  (i h5 h3) h3)))))) (o (o (o (o (s 3 (i (i h5 h4) h4)) (s 3 (i (i h5 h4) h4))) (o (s 3 (i (i h5 h4) h4))
  (s 3 (i (i h5 h4) h3)))) (o (o w3 w3) (o (s 3 (i (i h5 h4) h3)) w3))) (o (o (o (s 3 (i (i h5 h3) h3))
  (s 3 (i (i h5 h3) h3))) (o (s 3 (i (i h5 h3) h3)) (s 3 (i (i h5 h3) h3)))) (o (o (s 3 (i (i h5 h3) h3))
  w3) (o (s 3 (i (i h5 h3) h3)) (s 3 (i (i h5 h3) h3)))))))

theorem part354 : tree Four.pass direction 27 (L (L (L (R (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan354
  decide +kernel

private def plan355 : Four.Guide :=
  (o (o (o (o (o (s 3 (i (i (i h5 h5) h3) h3)) (s 3 (i (i (i h5 h5) h3) h3))) (o (s 3 (i (i (i h5 h5) h3)
  h3)) (s 3 (i (i (i h5 h5) h3) h3)))) (o (o (s 3 (i (i (i h5 h5) h3) h3)) (s 3 (i (i (i h5 h5) h3) h3)))
  (o (s 3 (i (i (i h5 h5) h3) h3)) (s 3 (i (i (i h5 h5) h3) h3))))) (o (o (o (s 3 (i (i (i h5 (i h5 h5))
  h3) h3)) (s 3 (i (i (i h5 (i h5 h5)) h3) h3))) (o (s 3 (i (i (i h5 (i h5 (i h5 h3))) h3) h3)) (s 3 (i
  (i (i h5 (i h5 (i h5 h3))) h3) h3)))) (o (o (s 3 (i (i (i h5 (i h5 h5)) h3) h3)) (s 3 (i (i (i h5 (i h5
  h3)) h3) h3))) (o (s 3 (i (i (i h5 (i h5 h3)) h3) h3)) (s 3 (i (i (i h5 (i h5 h3)) h3) h3)))))) (o (o
  (o (o (s 3 (i (i (i h5 h5) h3) h3)) (s 3 (i (i (i h5 h5) h3) h3))) (o (s 3 (i (i (i h5 h5) h3) h3)) (s
  3 (i (i (i h5 h5) h3) h3)))) (o (o (s 3 (i (i (i h5 h5) h3) h3)) (s 3 (i (i (i h5 h5) h3) h3))) (o (s 3
  (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o (s 3 (i (i (i h5 (i h5 h3)) h3) h3))
  (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 (i h5 h3)) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))
  (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s
  3 (i (i (i h5 h3) h3) h3)))))))

theorem part355 : tree Four.pass direction 27 (R (L (L (R (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))) = true := by
  apply Four.tree_of_quick plan355
  decide +kernel

private def plan356 : Four.Guide :=
  (o (o (o (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o
  w3 w3)))) (o (o (o (o w3 w3) (o w3 w3)) (o (s 3 (i (i (i h5 (i h5 h3)) h3) h3)) (s 3 (i (i (i h5 (i (i
  h5 (i h5 h3)) h3)) h3) h3)))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))))) (o (o (o (o (o w3
  w3) (o (s 3 (i (i (i h5 h3) h3) h3)) w3)) (o (o w3 w3) (o w3 w3))) (o (o (o (s 3 (i (i (i h5 h3) h3)
  h3)) w3) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3)))) (o (o w3 w3) (o w3 w3)))) (o
  (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3 w3))) (o (o (o w3 w3) (o w3 w3)) (o (o w3 w3) (o w3
  w3))))))

theorem part356 : tree Four.pass direction 28 (R (L (R (L (L (L (R (L (L (R (L (L (L (L start)))))))))))))) = true := by
  apply Four.tree_of_quick plan356
  decide +kernel

private def plan357 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i h5 (i h5 h3))) h3) h3)) (s 3 (i (i (i h5 (i h5 (i h5 h3))) h3) h3))) (o
  (s 3 (i (i (i h5 (i h5 (i h5 h3))) h3) h3)) (s 3 (i (i (i h5 (i h5 (i h5 h3))) h3) h3)))) (o (o (s 3 (i
  (i (i h5 (i h5 h3)) h3) h3)) (s 3 (i (i (i h5 (i h5 h3)) h3) h3))) (o (s 3 (i (i (i h5 (i h5 h3)) h3)
  h3)) (s 3 (i (i (i h5 (i h5 h3)) h3) h3))))) (o (o (o (s 3 (i (i (i h5 (i h5 (i (i h5 (i h5 (i h5 h3)))
  h3))) h3) h3)) (s 3 (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3))) (o (o (s 3 (i (i (i h5 (i h5 (i h5
  h3))) h3) h3)) (s 3 (i (i (i h5 (i h5 (i h5 h3))) h3) h3))) (s 3 (i (i (i h5 (i h5 (i (i h5 h3) h3)))
  h3) h3)))) (o (o (s 3 (i (i (i h5 (i h5 h3)) h3) h3)) (s 3 (i (i (i h5 (i h5 h3)) h3) h3))) (o (s 3 (i
  (i (i h5 (i h5 (i (i (i h5 h3) h3) h3))) h3) h3)) (s 3 (i (i (i h5 (i h5 h3)) h3) h3))))))

theorem part357 : tree Four.pass direction 26 (L (L (L (R (R (L (L (L (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan357
  decide +kernel

private def plan358 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i h5 h3)) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 (i
  h5 h3)) h3) h3)) (s 3 (i (i (i h5 (i h5 h3)) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i
  (i h5 h3) h3) h3))) (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))) (o (o (o (s 3 (i
  (i (i h5 (i h5 h3)) h3) h3)) (s 3 (i (i (i h5 (i h5 h3)) h3) h3))) (o (s 3 (i (i (i h5 (i h5 h3)) h3)
  h3)) (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h3)))) (o (o (s 3 (i (i (i h5 h3) h3) h3)) (s 3 (i (i (i h5
  h3) h3) h3))) (o (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h3)) (s 3 (i (i (i h5 h3) h3) h3))))))

theorem part358 : tree Four.pass direction 26 (R (L (L (R (R (L (L (L (R (L (L (R (L (L (L (L start)))))))))))))))) = true := by
  apply Four.tree_of_quick plan358
  decide +kernel

private def plan359 : Four.Guide :=
  (o (o (o (o (s 3 (i (i (i h5 (i h5 (i (i h5 (i h5 h5)) h3))) h3) h3)) (s 3 (i (i (i h5 (i h5 (i (i h5
  (i h5 (i (i h5 (i h5 h3)) h3))) h3))) h3) h3))) (o (s 3 (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3))
  (s 3 (i (i (i h5 (i h5 (i (i h5 h3) h3))) h3) h3)))) (o (o (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i
  (i h5 h3) h4) h4))) (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4)))) (o (s 3 (i (i (i
  h5 (i h5 (i (i h5 h3) h3))) h3) h3)) (o (s 3 (i (i (i h5 h3) h4) h4)) (s 3 (i (i (i h5 h3) h4) h4))))))
  (o (o (s 3 (i (i (i h5 (i (i h5 (i h5 h5)) (i (i (i (i (i h5 h5) h3) h3) h3) h3))) h3) h3)) (s 3 (i (i
  (i h5 (i (i h5 (i h5 (i h5 h5))) h3)) h3) h3))) (o (o (s 3 (i (i (i h5 (i h5 (i (i (i h5 h5) h3) h3)))
  h3) h3)) (s 3 (i (i (i h5 (i h5 (i (i (i h5 h3) h3) h3))) h3) h3))) (o (s 3 (i (i (i h5 (i h5 h3)) h3)
  h3)) (s 3 (i (i (i h5 (i (i h5 h5) h3)) h3) h3))))))

theorem part359 : tree Four.pass direction 25 (L (L (R (L (R (R (L (L (L (R (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan359
  decide +kernel

end D4
end Segments.Subdivision
