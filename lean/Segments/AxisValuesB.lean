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

theorem certify8 : block (tab 8) 0 11 = values 8 := by decide +kernel

theorem certify9 : block (tab 9) 0 11 = values 9 := by decide +kernel

theorem certify10 : block (tab 10) 0 11 = values 10 := by decide +kernel

theorem certify11 : block (tab 11) 0 11 = values 11 := by decide +kernel

theorem certify12 : block (tab 12) 0 11 = values 12 := by decide +kernel

theorem certify13 : block (tab 13) 0 11 = values 13 := by decide +kernel

theorem certify14 : block (tab 14) 0 11 = values 14 := by decide +kernel

theorem certify15 : block (tab 15) 0 11 = values 15 := by decide +kernel

theorem certify16 : block (tab 16) 0 11 = values 16 := by decide +kernel

end Calc
end Axis
end Segments
