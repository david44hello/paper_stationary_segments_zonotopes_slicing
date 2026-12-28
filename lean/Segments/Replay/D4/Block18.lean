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

private def plan185 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h4) h2)) (s 2 (i (i (i (i h5 h5) h3) h3) h2))) (o (s 2 (i (i (i
  (i h5 h5) h3) h3) h2)) (s 2 (i (i (i (i h5 h5) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h3)
  h2)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h5) h3) h3) h2)) (s 2 (i (i (i (i h5
  h5) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h2)) (s 2 (i (i (i (i h5 h5) h3) h3) h2)))
  (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2)))) (o (o (s 2
  (i (i (i (i h5 h5) h3) h3) h2)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 h5))
  h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4))))))

theorem part185 : tree Four.pass direction 24 (R (R (L (L (R (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan185
  decide +kernel

private def plan186 : Four.Guide :=
  (o (o (o (o (o (s 2 (i (i (i h5 h3) h4) h4)) (s 2 (i (i (i h5 h3) h4) h4))) (o (s 2 (i (i (i h5 h3) h4)
  h4)) (s 2 (i (i (i h5 h3) h3) h4)))) (o (o (s 2 (i (i (i h5 h3) h3) h4)) (s 2 (i (i (i h5 h3) h3) h4)))
  (o (s 2 (i (i (i h5 h3) h3) h4)) (s 2 (i (i (i h5 h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3)
  h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i
  h5 h5) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))
  (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))))) (o (o (o (o (s 2 (i (i
  (i h5 h3) h3) h4)) (s 2 (i (i (i h5 h3) h3) h4))) (o (s 2 (i (i (i h5 h3) h3) h4)) (s 2 (i (i (i h5 h3)
  h3) h4)))) (o (o (s 2 (i (i (i h5 h3) h3) h4)) (s 2 (i (i (i h5 h3) h3) h4))) (o (s 2 (i (i (i h5 h3)
  h3) h4)) (s 2 (i (i (i h5 h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i
  (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))))
  (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5
  h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))))))

theorem part186 : tree Four.pass direction 25 (L (R (L (R (R (R (R (R (L (L (L (L (R (L (L (L (L start))))))))))))))))) = true := by
  apply Four.tree_of_quick plan186
  decide +kernel

private def plan187 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5
  h5) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))
  (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)))) (o (o (s 2
  (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 h5))
  h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4))))))

theorem part187 : tree Four.pass direction 24 (L (R (R (L (R (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan187
  decide +kernel

private def plan188 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i
  (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 h5) h3) h3)
  h4)) (s 2 (i (i (i (i h5 h5) h3) h3) h4))) (o (s 2 (i (i (i (i h5 h5) h3) h3) h4)) (s 2 (i (i (i (i h5
  h5) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5))
  h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3)
  h4)))) (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)))
  (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4))))))

theorem part188 : tree Four.pass direction 24 (R (R (R (L (R (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan188
  decide +kernel

private def plan189 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h5)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h5)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3)
  h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2
  (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))))

theorem part189 : tree Four.pass direction 24 (L (L (L (R (R (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan189
  decide +kernel

private def plan190 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4))) (o (s 2 (i (i (i (i h5
  (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i
  h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5
  h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 (i h5
  h5))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5
  h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))))))

theorem part190 : tree Four.pass direction 24 (R (L (L (R (R (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan190
  decide +kernel

private def plan191 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o
  (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5
  (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3)
  h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2
  (i (i (i (i h5 (i h5 h3)) h3) h3) h2))))))

theorem part191 : tree Four.pass direction 24 (L (R (L (R (R (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan191
  decide +kernel

private def plan192 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o
  (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5
  (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h2)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3)
  h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2
  (i (i (i (i h5 (i h5 h3)) h3) h3) h4))))))

theorem part192 : tree Four.pass direction 24 (R (R (L (R (R (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan192
  decide +kernel

private def plan193 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4))) (o
  (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4))))
  (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4))) (o (s 2
  (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4))))) (o
  (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3)
  h4))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)))) (o
  (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3)
  h4))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3)
  h3) h4))))))

theorem part193 : tree Four.pass direction 24 (L (L (R (R (R (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan193
  decide +kernel

private def plan194 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h5)) h3) h3) h4))) (o
  (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4))))
  (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h5))) h3) h3)
  h4))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3)
  h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i h5
  h3))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 (i
  h5 h3))) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5 (i
  h5 (i h5 h3))) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 (i h5 h3))) h3) h3) h4)) (s 2 (i (i (i (i h5
  (i h5 (i h5 h3))) h3) h3) h4))))))

theorem part194 : tree Four.pass direction 24 (R (L (R (R (R (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan194
  decide +kernel

private def plan195 : Four.Guide :=
  (o (o (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o
  (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)))) (o (o (s 2 (i
  (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5
  (i h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))))) (o (o (o (s 2 (i (i (i (i h5 (i
  h5 h3)) h3) h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3)
  h3) h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)))) (o (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3)
  h4)) (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4))) (o (s 2 (i (i (i (i h5 (i h5 h3)) h3) h3) h4)) (s 2
  (i (i (i (i h5 (i h5 h3)) h3) h3) h4))))))

theorem part195 : tree Four.pass direction 24 (L (R (R (R (R (R (R (R (R (L (L (L (L (R (L (L (L (L start)))))))))))))))))) = true := by
  apply Four.tree_of_quick plan195
  decide +kernel

end D4
end Segments.Subdivision
