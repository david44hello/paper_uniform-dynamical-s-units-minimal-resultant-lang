# What to Read — Uniform Dynamical S-Units and Minimal-Resultant Dynamical Lang

A reader's map to `DynSUnits` (Lean `v4.35.0`, `module` mode, 38 mapped declarations):

1. **Trust surface (definitions & explicit premises):**
   - `DynSUnits/Defs/Core.lean` — Explicit constants from §§3, 5, 6, 7 (`C_param`, `J_param`, `k_param`, `A_d`, `a_param`, `c_d`, `L_param`, `rho_param`, `C_star`, `m_amp`, `ell_param`, `B_eff_formula`, `kappa_eff`, `kappa_ell_formula`, `unionRootCount`, `B_skew`, `B_aff`, `B_proj`, `p_early`, `delta_early`, `g_late`, `C_eff_coset`, `C_int_formula`, `g_ppd`, `N_eff_ppd`, `logdPlus`), orbit/preperiodicity/nonexceptionality definitions, `SplitMap`, `mobiusAct`, and `SkewTowerStep`.
   - `DynSUnits/Defs/Inputs.lean` — Explicit hypothesis structures (zero custom axioms):
     - `Vojta1DHyp` (`[OAI26]` Corollary 1.1 on the three-marked line; no degree bound on `E ⊇ ℚ(x)`).
     - `VojtaProductHyp` (`[OAI26]` Theorem A + field-enlargement monotonicity on `(ℙ¹)^m` at `ε = 1/2`, with explicit `tupleDeg t ≤ D` and off-boundary guards `∀ j, t j ≠ 0 ∧ t j ≠ 1`).
     - `RationalMapModel`, `BoundedDegreeUnionModel`, `EllipticLattesModel`, `CosetOrbitModel`, `SIntegral1DModel` (uses only `Vojta1DHyp` among Vojta inputs), and `PPDModel`.
2. **Public theorem interface:**
   - `DynSUnits/Paper/Statements.lean` — All 38 mapped declarations (`25` unconditional pure-Mathlib results + `13` conditional `PROVED-GIVEN` deductions), wired to private proof modules with zero `sorry` and zero warnings in `lean/`.
3. **Proof modules:**
   - `DynSUnits/Proofs/Depth5Preimages.lean` — Pure-Mathlib proofs of Lemma A.3(1) (`#f^{-5}(β) ≥ 3`) and Lemma A.3(2) (periodic off-cycle depth `≤ 8` branch).
   - `DynSUnits/Proofs/AlgebraicCores.lean` — Pure-Mathlib proofs of sign-cancellation, exact finite Bernoulli powerset probabilistic row sparsification (`p = 1/(4t)`) + linear independence, upper-triangular valuation minor linear independence, multivariate polynomial grid non-vanishing, infinite-order Möbius `≤ 2` preperiodic points (Lemma 6.5), Plücker polynomial identities (Lemma A.2(3)), Lattès twist algebraic identities (Corollary 5.3), and sharpness examples (Remarks 6.7 & 7.1).
   - `DynSUnits/Proofs/UniformBounds.lean` — Proofs of Proposition 3.3 `k`-smallest selection, Proposition 4.2 geometric telescoping, conditional Theorem 1.3 (`D`-independent `c_d`, 6-slot distinct-quadruple averaging, product amplification on `(ℙ¹)^m`, using the supplied Northcott count), and conditional Theorem 1.4(1)–(3) (Dynamical Lang, bounded-degree union count, Lattès torsion `≤ 2 B4` and Lang–Silverman comparison).
   - `DynSUnits/Proofs/HigherDim.lean` — Proofs of Theorem 1.5(1) (Proposition 6.1 split maps & universal factorwise Dynamical Lang from pointwise bounds), Proposition 6.3 (skew rigidity degree cancellation), Theorem 1.5(2) (Theorem 6.6 skew-product tower step via `Core.SkewTowerStep`), and Theorem 1.5(3) (Theorem 6.8(1)–(2) affine triangular tower step via `Core.SkewTowerStep`, diagonal nonvanishing, and `ℙ^N` stratum summation).
   - `DynSUnits/Proofs/CosetsAndSIntegral.lean` — Proofs of Proposition 7.2 (early hits via probabilistic row sparsification), Proposition 7.3 (late hits via depth-5 preimages, `Vojta1DHyp.vojta_3mk` at `η = 1`, and upper-triangular rank), Theorem 1.1 (`C_eff_coset` comparing supplied finite-hit count + 1 and preperiodic cap + `S`-unit arithmetic substitution), Theorem 1.2(1) (1D-only-Vojta relative `S`-integrality invoking `vojta_3mk` at `η = 1` + early `≤ 3|S|` from `k B ≤ k B / 4 + 2 B |S|` + normalized-model log elimination), and Theorem 1.2(2) (non-periodic & periodic PPD invoking `vojta_3mk` at `η = 1` and deriving terminal contact & primitivity via good-reduction congruence propagation).
   - `DynSUnits/Proofs/Witnesses.lean` — Eight toy consistency witnesses (`nv_*`) proving all 8 explicit interface structures in `DynSUnits/Defs/Inputs.lean` are inhabited (not covering `Core.SkewTowerStep`).
4. **Audit & verification artifacts:**
   - `CLAIM_MAP.tsv` — Exact row-by-row paper numbering, TeX lines, declaration names, and scope notes.
   - `AUDIT.md` — Machine-generated kernel axiom report (`scripts/audit.py`).
   - `AUDIT_NOTES.md` — Explicit provenance, scope boundaries, and proof details.
