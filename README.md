# Zonotopes with Up to Six Extra Generators Never Exceed the Cube's Isotropic Constant, with Equality Only for Parallelepipeds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/BZXTL.TFDXT  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25690490  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25688162

## Abstract

For every n ≥ 1, among all full-dimensional linear images of the cube [-1, 1]^(n+6) in R^n, the isotropic constant is maximized precisely by origin-centered parallelepipeds. More generally, for every dimension n ≥ 3 we prove a stationary-segment reduction for any origin-symmetric convex body with a segment summand: if the isotropic constant is stationary in the segment length and deleting that segment leaves at most 6/(n+6) of the volume, then the normalized covariance determinant increases strictly upon quotienting by the segment direction, unless the body is a prism along that direction. As a self-contained analytic input in dimension three, we also prove the sharp variance bound for every real symmetric 2×2 quadratic form on a uniform isotropic origin-symmetric planar convex body, Var(Z^T N Z) ≤ 2 tr(N^2) - (3/5)(tr N)^2, with equality for nonzero N precisely for squares whose diagonals lie along an eigenbasis of N, via the sharp directional fourth-moment inequality E[(u^T Z)^2 |Z|^2] ≤ 14/5. The proof combines this planar variance theorem and its retained support deficit with a high-dimensional quadratic variance estimate, a sharp lower-tail comparison for concave functions, nonlinear ray-wise chord pairing, Hermite interpolation for inverse eigenvalues, and two auxiliary lifted convex bodies controlling the largest eigenvalue of an inverse covariance discrepancy in dimension four. The proof is computer-assisted: four exact integer-coefficient polynomial expansions certify the planar fourth-moment inequality in Appendix A, and finitely many exact rational subdivision checks cover dimensions three through fifty-nine in Sections 6–9; every check is specified in full so that it can be reproduced from the paper.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_stationary_segments_zonotopes_slicing/tree/main/lean

The [Lean formalization](lean/README.md) accompanies [version 2](https://doi.org/10.5281/zenodo.25690490) and covers all four main theorems, including their equality cases.

Theorem 1.1 on zonotopes and Theorem 1.2 on stationary segments take the cited variance bound `Published.VarianceBound` as an explicit hypothesis. This inequality is [Theorem 1.1 of Goel, version 2](https://doi.org/10.5281/zenodo.25677927). It is not proved here. The planar Theorems 1.3 and 1.4 and the radial case of Theorem 1.3 need no additional input.

`lake comparator` matched the five proved statements to their Lean specifications. All seven checker runs passed across five distinct kernel implementations, including Lean 4 and nanoda. See the [verification instructions](lean/README.md#reading-and-checking), [proof guide](lean/WHAT_TO_READ.md), and [claim map](lean/CLAIM_MAP.tsv).

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stationary_segments_zonotopes_slicing/

## Contents

- `paper/stationary_segments_zonotopes_v2.pdf`: the paper (v2, 24 pages).
- `paper/stationary_segments_zonotopes_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 files and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved (see `LICENSE`).
- Third-party work under `lean/`: see [lean/NOTICE](lean/NOTICE) and `lean/licenses/`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_stationary_segments_zonotopes_slicing/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_stationary_segments_zonotopes_slicing/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 13:55:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981849** (`2026-12-27 14:21:40 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_stationary_segments_zonotopes_slicing/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_stationary_segments_zonotopes_slicing/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 15:37:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981864** (`2026-12-27 15:52:51 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_stationary_segments_zonotopes_slicing/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_stationary_segments_zonotopes_slicing/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (648 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 10:37:53 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 10:37 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
