-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Guided
public import Segments.ThreeTestDefs

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false

namespace Subdivision
abbrev leftThree (p : Rect) := (p.split (ThreeTest.direction p)).1
abbrev rightThree (p : Rect) := (p.split (ThreeTest.direction p)).2
end Subdivision

end Segments
