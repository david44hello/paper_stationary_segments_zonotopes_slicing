-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FastCuts

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Subdivision

private abbrev l := Plan.leaf
private abbrev b := Plan.fork

private def splits : Plan :=
  (b (b (b (b (b (b (b (b (b (b (b (b l l) (b (b l (b l l)) l)) l) (b (b (b (b (b l (b (b l l) (b
  l (b l (b l l))))) (b l (b (b l (b (b (b l (b l l)) (b l (b l l))) (b l (b (b l l) (b l l))))) (b
  l (b (b l (b (b l l) l)) l))))) (b l (b (b (b l l) (b (b (b (b (b l l) (b l l)) l) (b (b (b l l)
  (b l l)) (b (b l l) (b l l)))) l)) l))) (b l (b (b (b (b (b (b l (b (b l l) (b l l))) l) (b (b l
  l) (b l l))) (b l (b (b l l) (b l l)))) (b l (b (b (b l l) (b l l)) l))) (b l (b (b (b (b l l) l)
  l) (b l l)))))) (b l (b (b l (b (b (b l l) (b l l)) l)) l)))) l) (b (b (b (b l l) (b (b (b (b (b
  (b l l) l) l) (b l l)) (b l l)) (b l l))) l) (b l l))) l) (b (b l l) l)) (b l l)) (b (b l l) (b
  l l))) (b (b (b (b (b l l) l) l) (b l l)) l)) l)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 24000 in
theorem verified28 : verified 27 = true := by
  unfold verified
  apply tree_of_quick splits
  decide +kernel

end Subdivision
end Segments
