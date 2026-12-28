-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.Guided

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

namespace Subdivision
abbrev L (p : Rect) := (p.split (direction p)).1
abbrev R (p : Rect) := (p.split (direction p)).2
end Subdivision
end Segments
