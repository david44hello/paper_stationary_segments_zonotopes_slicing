-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.AxisCalc

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments
set_option autoImplicit false
namespace Axis

namespace Calc

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem certify6 : block (tab 6) 0 11 = values 6 := by decide +kernel

theorem certify0 : block (tab 0) 0 11 = values 0 := by decide +kernel

theorem certify1 : block (tab 1) 0 11 = values 1 := by decide +kernel

theorem certify2 : block (tab 2) 0 11 = values 2 := by decide +kernel

theorem certify3 : block (tab 3) 0 11 = values 3 := by decide +kernel

theorem certify4 : block (tab 4) 0 11 = values 4 := by decide +kernel

theorem certify5 : block (tab 5) 0 11 = values 5 := by decide +kernel

theorem certify7 : block (tab 7) 0 11 = values 7 := by decide +kernel

end Calc
end Axis
end Segments
