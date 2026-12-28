-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Segments.FourGuide

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Segments

set_option autoImplicit false

namespace Four.Short

abbrev o := Guide.fork
abbrev i := Inner.fork
abbrev p := Guide.primary
abbrev s := Guide.split
abbrev w2 := Guide.whole 2
abbrev w3 := Guide.whole 3
abbrev w4 := Guide.whole 4
abbrev w5 := Guide.whole 5
abbrev h2 := Inner.test 2
abbrev h3 := Inner.test 3
abbrev h4 := Inner.test 4
abbrev h5 := Inner.test 5

end Four.Short

end Segments
