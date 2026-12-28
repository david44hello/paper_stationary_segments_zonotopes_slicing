<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs check inside Lean's kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the five proved theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stationary_segments_zonotopes_slicing/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# Zonotopes with up to six extra generators

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_stationary_segments_zonotopes_slicing).

Lean 4 source: https://github.com/david44hello/paper_stationary_segments_zonotopes_slicing/tree/main/lean

The five Lean statements cover all four main theorems of [version 2](https://doi.org/10.5281/zenodo.25690490). The three planar statements (Theorems 1.3 and 1.4 and the radial case of Theorem 1.3) need only the hypotheses in the paper. The other two, Theorems 1.1 and 1.2, take `Published.VarianceBound` as an explicit hypothesis. This cited inequality is not proved here.

| Result | Conclusion in Lean | Additional input |
| --- | --- | --- |
| Theorem 1.1 | In dimension n ≥ 1, a full-dimensional origin-centered zonotope with at most n + 6 generators satisfies the cube bound. Equality holds exactly for parallelepipeds. | `Published.VarianceBound` |
| Theorem 1.2 | In dimension n ≥ 3 let K be the sum of an origin-symmetric compact convex set and a centered segment of positive length in a unit direction, with K having interior. Assume stationarity and that deletion leaves at most 6/(n + 6) of the volume. Orthogonal projection along the segment preserves the normalized covariance determinant for prisms along that direction and strictly increases it otherwise. | `Published.VarianceBound` |
| Theorem 1.3 | For a uniform isotropic origin-symmetric planar convex body and every symmetric matrix N, the variance of ZᵀNZ is at most 2 tr(N²) − (3/5) tr(N)². For nonzero N, equality holds exactly for squares with diagonal directions along eigenvectors of N. | None |
| Theorem 1.3, radial case | For uniform Z on an origin-symmetric planar convex body with identity covariance, the variance of the squared norm is at most 8/5, with equality precisely for squares. | None |
| Theorem 1.4 | For uniform Z on an origin-symmetric planar convex body with identity covariance and each unit vector u, the mean of (uᵀZ)² times the squared norm of Z is at most 14/5. Equality for any one unit direction characterizes squares. | None |

For Theorem 1.1 the file uses the normalization in Section 1. The quantity bounded by one is 12ⁿ times the determinant of the covariance divided by the square of the volume. This is the 2n-th power of √12 times the isotropic constant, with both factors inside the power.

The sole external mathematical input, [`Published.VarianceBound`](Segments/Inputs/Published.lean), is Theorem 1.1 in D. Goel, [The Sharp Slicing Conjecture for Symmetric Convex Bodies and Its Entropy Form Stand or Fall Together, Equality Cases Included](https://doi.org/10.5281/zenodo.25677927), version 2. It bounds the variance of a quadratic form with real symmetric matrix N by 5.49 tr(N²) for upper semicontinuous even isotropic log-concave probability densities.

## Reading and checking

Start with [the definitions](Segments/Defs.lean), [the main deductions](Segments/Results.lean) and [the planar results](Segments/PlanarTheorems.lean). The [guide](WHAT_TO_READ.md) explains the finite checks and differences in proof strategy. The [claim map](CLAIM_MAP.tsv) lists declaration names.

All seven checker runs passed across five distinct kernel implementations on the same unsplit proof export. The [verification checks](WHAT_TO_READ.md#verification-checks) describe each run, including the two versions of nanoda.

Use Lean 4.37.1 and the Mathlib revision pinned in this folder. Allow several hours for verification. A 16-thread build from scratch used 20.41 GiB at peak. From this directory, run

```sh
lake exe cache get
./scripts/check.sh
```

The script builds `RegistrySolution`, checks the five axiom reports and runs `lake comparator`. A successful comparison ends with `Your solution is okay!` The five open proof slots in `RegistryChallenge.lean` specify the statements for comparison. They are isolated from the solution. The additional independent checks described in the guide ran separately.

Copyright (C) Dave Goel 2026–now. Licensed under CC-BY-NC-SA-4.0 for new work.

[Third-party notices](NOTICE) identify the adapted sources and their licenses.
