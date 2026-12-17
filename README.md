# The Uniform Dynamical S-Unit Conjecture Holds with Linear Bounds; Dynamical Lang Captures Minimal Resultants

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** v2 (December 17, 2026; first version December 13, 2026)  
**Zenodo DOI (latest version):** [10.5281/zenodo.25152441](https://doi.org/10.5281/zenodo.25152441)  
**Hexagon Math:** [hexagonmath.org/2612.01670](https://hexagonmath.org/2612.01670)

## Abstract

Using the effective truncated Vojta inequality of OpenAI (December 2026), we prove linear-in-rank orbit arithmetic bounds and minimal-resultant Dynamical Lang bounds for all degree-d rational maps f : P^1_K -> P^1_K over [K : Q] <= D. For any degree-t R in K(z) with a nonexceptional zero or pole, x in P^1(K), and coset alpha*Gamma of a rank-r subgroup Gamma subset Qbar^*, at most C_eff(d, t, D)(1 + r) distinct orbit points satisfy R(y) in alpha*Gamma, resolving Krieger et al.'s uniform dynamical S-unit conjecture linearly in |S| at fixed D (optimal in r for general Gamma). Using solely 1-dimensional Vojta gives linear-in-|S| relative S-integrality up to an initial log term; our height bounds remove this term for minimal models and give uniform primitive prime divisors for minimal models and bounded-height nonexceptional (including periodic) targets. Global interpolation and Baker's digit determinant further capture minimal resultants across twists, a D-independent small-points threshold, minimal-discriminant Lang–Silverman bounds via Lattes maps, and rational skew-product uniformity. The combinatorial and algebraic core of these proofs is verified in Lean.

## Lean 4 formalization

The folder [`lean/`](lean/) contains a Lean 4 formalization of the combinatorial and algebraic core of the paper's proofs (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`; the comparator challenge is in [`comparator/`](comparator/)). 38 statements of the paper have Lean counterparts: 17 are proved outright (several in the form of their algebraic or combinatorial core), 13 — covering Theorems 1.1–1.5 and Propositions 7.2–7.3 — are deduced in Lean from explicitly stated hypotheses, and 8 are consistency checks that those hypotheses can be satisfied. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope and how to verify.

## Contents

- `paper_113-A_A_v2_72e20cbf.pdf` — Standalone preprint, version v2 (28 pages, 2 figures).
- `paper_113-A_A_v2_72e20cbf.tex` — Single-file LaTeX source compiling to the PDF above with `pdflatex`.
- `lean/`, `comparator/` — Lean 4 formalization and comparator challenge (Apache License 2.0).
- Earlier version: tag [`v1.03`](https://github.com/david44hello/paper_uniform-dynamical-s-units-minimal-resultant-lang/tree/v1.03).

## License

The paper (PDF and LaTeX source) is copyright Dave Goel, all rights reserved. The Lean formalization (`lean/` and `comparator/`) is licensed under the Apache License 2.0; see `LICENSE`.
