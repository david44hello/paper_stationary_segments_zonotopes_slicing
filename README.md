# Zonotopes with Up to Five Extra Generators Never Exceed the Cube's Isotropic Constant, with Equality Only for Parallelepipeds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/BZXTL.TFDXT  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25688163  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25688162

## Abstract

For every n ≥ 1, among n-dimensional linear images of the cube [-1, 1]^(n+5), the isotropic constant is maximized precisely by origin-centered parallelepipeds. More generally, we prove a stationary-segment reduction for any origin-symmetric convex body of dimension n ≥ 3 with a segment summand: if the isotropic constant is stationary in the segment length and deleting the segment leaves at most 5/(n+5) of the volume, then the normalized covariance determinant increases strictly on quotienting by the segment direction, unless the body is a prism along that direction. The proof combines a variance inequality for quadratic forms with comparisons of chord lengths against two families of capped random variables and ray-wise chord matching. The proof is computer-assisted: finitely many rational inequalities for dimensions three through twenty-one are verified in exact arithmetic, and every check is specified in full in Sections 6 and 7 so that it can be reproduced from the paper.

## Contents

- `paper/stationary_segments_zonotopes_v1.pdf`: the paper (v1, 11 pages).
- `paper/stationary_segments_zonotopes_v1.tex`: its LaTeX source.
- `lean/`: placeholder folder (will hold the Lean proof of this paper when available).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 13:55:21 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-27 13:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
