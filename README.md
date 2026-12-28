# Zonotopes with Up to Six Extra Generators Never Exceed the Cube's Isotropic Constant, with Equality Only for Parallelepipeds

Dave Goel

Copyright (C) Dave Goel 2026–now. Licensed under CC-BY-NC-SA-4.0 for new work. See the [notices](lean/NOTICE) for third-party work.

For n ≥ 1 the zonotopes here are sums of at most n + 6 origin-centered segments whose generators span the n-dimensional space.

The [Lean formalization](lean/README.md) accompanies [version 2](https://doi.org/10.5281/zenodo.25690490) and covers all four main theorems, including their equality cases.

Theorem 1.1 on zonotopes and Theorem 1.2 on stationary segments take the cited variance bound `Published.VarianceBound` as an explicit hypothesis. This inequality is [Theorem 1.1 of Goel, version 2](https://doi.org/10.5281/zenodo.25677927). It is not proved here. The planar Theorems 1.3 and 1.4 and the radial case of Theorem 1.3 need no additional input.

`lake comparator` matched the five proved statements to their Lean specifications. All seven checker runs passed across five distinct kernel implementations, including Lean 4 and nanoda. See the [verification instructions](lean/README.md#reading-and-checking) and [proof guide](lean/WHAT_TO_READ.md).

Lean 4 source: https://github.com/david44hello/paper_stationary_segments_zonotopes_slicing/tree/main/lean
