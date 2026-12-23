# The Uniform Dynamical S-Unit Conjecture Holds with Linear Bounds; Dynamical Lang Captures Minimal Resultants

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/ENSKA.CREZH  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25570603  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25152441  
**Hexagon:** https://hexagonmath.org/2612.01670  

## Summary

Using the effective truncated Vojta inequality of OpenAI (December 2026), we prove linear-in-rank orbit arithmetic bounds and minimal-resultant Dynamical Lang bounds for all degree-d rational maps f : P^1_K -> P^1_K over [K : Q] <= D. For any degree-t R in K(z) with a nonexceptional zero or pole, x in P^1(K), and coset alpha Gamma of a rank-r subgroup Gamma subset Qbar*, at most C_eff(d, t, D)(1 + r) distinct orbit points satisfy R(y) in alpha Gamma, resolving Krieger et al.'s uniform dynamical S-unit conjecture linearly in |S| at fixed D (optimal in r for general Gamma). Using solely 1-dimensional Vojta gives linear-in-|S| relative S-integrality up to an initial log term; our height bounds remove this term for minimal models and give uniform primitive prime divisors for minimal models and bounded-height nonexceptional (including periodic) targets. Global interpolation and Baker's digit determinant further capture minimal resultants across twists, a D-independent small-points threshold, minimal-discriminant Lang-Silverman bounds via Lattes maps, and rational skew-product uniformity.

## Repository Contents

- `paper/uniform_dynamical_s_units_minimal_resultant_lang_v3.pdf` — Frozen `v3` manuscript PDF (28 pages).
- `paper/uniform_dynamical_s_units_minimal_resultant_lang_v3.tex` — Public LaTeX source for `v3`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_uniform-dynamical-s-units-minimal-resultant-lang/tree/v2/lean), Apache License 2.0).
- Earlier releases: tags [`v1.03`](https://github.com/david44hello/paper_uniform-dynamical-s-units-minimal-resultant-lang/tree/v1.03), [`v2`](https://github.com/david44hello/paper_uniform-dynamical-s-units-minimal-resultant-lang/tree/v2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_uniform-dynamical-s-units-minimal-resultant-lang/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 21 of 38 checked statements are proved unconditionally (13 standalone algebraic and combinatorial steps comprising Lemma 6.5, degree cancellation in Proposition 6.3, Plücker identities of Lemma A.2, Lattès identities behind Corollary 5.3, selection and telescoping steps of Propositions 3.3 and 4.2, sign-cancellation, row-sparsification, and triangular-rank steps of Propositions 7.2 and 7.3, the grid step of Theorem 1.3, the projective summation step of Theorem 1.5 part 3, and sharpness witnesses of Remarks 6.7 and 7.1, together with 8 toy non-arithmetic consistency witnesses inhabiting the interface structures), and 17 (both parts of Lemma A.3, the S-unit reindexing of Theorem 1.1, the normalized-model elimination of Theorem 1.2 part 1, and the 13 conditional deductions covering Theorems 1.1–1.5 and Propositions 7.2–7.3) are proved from the Riemann–Hurwitz singleton-fiber bound, the truncated Vojta inequality of OpenAI, December 2026 with only its one-dimensional case used for Theorem 1.2, and unformalized height, interpolation, collision, discriminant, proximity, Northcott, elliptic-twist, and skew-tower hypotheses established in Sections 2–7 and Appendix A of this paper, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Full Theorems 1.1–1.5, Propositions 3.1, 3.3, 4.2, 7.2, and 7.3, Lemmas 3.2, A.1, A.2, and A.3, the geometric instantiations of the interface structures, and effectivity of the constants are not formalized as stated.

## License

The paper (PDF and LaTeX source) is copyright Dave Goel, all rights reserved. The Lean formalization (`lean/` and `comparator/`) is licensed under the Apache License 2.0; see `LICENSE`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:30:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981322** (`2026-12-23 15:39:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
