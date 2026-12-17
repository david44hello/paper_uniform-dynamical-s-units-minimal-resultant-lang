# Lean 4 Formalization — Uniform Dynamical S-Units and Minimal-Resultant Dynamical Lang

Local Lean `v4.35.0` (`module`-mode) formalization accompanying:

> **The Uniform Dynamical $S$-Unit Conjecture Holds with Linear Bounds; Dynamical Lang Captures Minimal Resultants** (`v1.03`, Dave Goel, Zenodo `25152442`, Hexagon `2612.01670`).

## Scope & Structure

- **Zero custom axioms, zero `sorry`, and zero warnings in the solution (`lean/`).** Every mapped declaration depends solely on Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **38 mapped declarations** in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv):
  - **25 unconditional pure-Mathlib results**, including:
    - Lemma A.3(1)–(2): depth-5 three-preimage lemma and periodic off-cycle depth `≤ 8` branch (`DynSUnits/Proofs/Depth5Preimages.lean`).
    - Proposition 7.2 Steps 2–3: sign-cancellation inequality and finite Bernoulli powerset probabilistic row sparsification (`p = 1/(4t)`) yielding linearly independent columns (`DynSUnits/Proofs/AlgebraicCores.lean`).
    - Proposition 7.3: upper-triangular valuation minor linear independence (`DynSUnits/Proofs/AlgebraicCores.lean`).
    - Theorem 1.3 grid step: multivariate polynomial non-vanishing on Cartesian grids `X^m` (`DynSUnits/Proofs/AlgebraicCores.lean`).
    - Lemma 6.5: infinite-order Möbius transformations in `GL(2, K)` (`CharZero K`, `IsAlgClosed K`) have at most 2 preperiodic points (`DynSUnits/Proofs/AlgebraicCores.lean`).
    - Lemma A.2(3) Plücker polynomial identities, Corollary 5.3 Lattès twist algebraic identities, Proposition 3.3 `k`-smallest selection, Proposition 4.2 geometric telescoping, Proposition 6.3 skew-rigidity degree cancellation, Theorem 6.8(2) diagonal nonvanishing & stratum summation, Theorem 1.1 `S`-unit arithmetic substitution, Theorem 1.2(1) normalized-model log elimination, sharpness examples (Remarks 6.7 & 7.1), and 8 toy consistency witnesses (`nv_*`) showing that all 8 interface structures in `DynSUnits/Defs/Inputs.lean` are inhabited (not covering `Core.SkewTowerStep`).
  - **13 conditional deductions (`PROVED-GIVEN`)** providing conditional deductions toward all five main theorems (`1.1`–`1.5`), Propositions `7.2`–`7.3`, Corollaries `5.1` & `5.3`, and Theorems `6.6` & `6.8(1)` from explicit hypothesis structures in `DynSUnits/Defs/Inputs.lean` (`VojtaProductHyp` & `Vojta1DHyp` citing `[OAI26]` Theorem A & Corollary 1.1, plus explicit arithmetic-dynamics height/place/reduction bridges), pointwise bounds (`thm_1_5_part1_split`), and `DynSUnits/Defs/Core.lean` (`SkewTowerStep` for `thm_1_5_part2_skew_step` and `thm_1_5_part3_tri_aff_step`).
  - **Strict 1D-only Vojta separation:** `thm_1_2_part1_s_integral_1D` uses only `Vojta1DHyp` among Vojta premises (zero reference to `VojtaProductHyp` or Theorems 1.3–1.4), alongside the explicit early proximity (`≤ 3|S|`), contact, field/descent, and error-budget fields of `SIntegral1DModel`.

## Layout

- `DynSUnits/Defs/Core.lean` — Explicit constants, orbit/preperiodic/nonexceptional definitions, split maps, Möbius action, and `SkewTowerStep`.
- `DynSUnits/Defs/Inputs.lean` — Explicit hypothesis interfaces (`Vojta1DHyp`, `VojtaProductHyp`, `RationalMapModel`, `BoundedDegreeUnionModel`, `EllipticLattesModel`, `CosetOrbitModel`, `SIntegral1DModel`, `PPDModel`).
- `DynSUnits/Proofs/` — Modular proofs (`Depth5Preimages.lean`, `AlgebraicCores.lean`, `UniformBounds.lean`, `HigherDim.lean`, `CosetsAndSIntegral.lean`, `Witnesses.lean`).
- `DynSUnits/Paper/Statements.lean` — Public theorem interface (38 mapped declarations).
- `CLAIM_MAP.tsv`, `AUDIT.md`, `AUDIT_NOTES.md`, `WHAT_TO_READ.md` — Claim provenance, machine-generated kernel axiom audit, and reader guide.

## Verification

```bash
cd lean
./scripts/check.sh
./scripts/kernel_replay.sh
```
