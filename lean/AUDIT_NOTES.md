# Audit Notes — Uniform Dynamical S-Units and Minimal-Resultant Dynamical Lang

## Summary
- **Paper:** *The Uniform Dynamical $S$-Unit Conjecture Holds with Linear Bounds; Dynamical Lang Captures Minimal Resultants* (`v1.03`, Zenodo `25152442`, Hexagon `2612.01670`, GitHub tag `v1.03` commit `2bfa873d04402f8677db7814eb1294eade694e91`, frozen PDF MD5 `f8fe1092acd665c25a418d4159512e7a`, frozen TeX MD5 `06d05a20900ae5a58e673b87c7843ec1`).
- **Assessment scope:** Local Lean `v4.35.0` (`module` mode) formalization providing `25` unconditional pure-Mathlib results and `13` conditional `PROVED-GIVEN` deductions toward all five main theorems (`1.1`–`1.5`) across `38` mapped declarations. In the solution (`lean/`), there are zero custom axioms, zero `sorry`, and zero warnings; every mapped declaration depends only on `[propext, Classical.choice, Quot.sound]`.
- **Mathematical review of posted `v1.03`:** All 1,156 TeX lines checked end-to-end; zero mathematical errors or discrepancies found.

## Cited Prior Results & Scope Boundaries
1. **Effective Truncated Vojta (`[OAI26]`, commit `0a7d702`, pp. 2–3):**
   - `Vojta1DHyp` encodes Corollary 1.1 on the three-marked line (`[0] + [1] + [∞]` on `ℙ¹_ℤ`, `S = {∞}`), with `(1 + η)` factor and no degree bound on the containing field `E ⊇ ℚ(x)`. Invoked at `η = 1` in `prop_7_3_late_hits`, `thm_1_2_part1_s_integral_1D`, and both cases of `thm_1_2_part2_ppd`.
   - `VojtaProductHyp` encodes Theorem A on `Y = (ℙ¹)^m` over `ℚ` at `ε = 1/2` together with field-enlargement monotonicity, including explicit tuple-field degree bound `tupleDeg t ≤ D` and off-boundary guards `∀ j, t j ≠ 0 ∧ t j ≠ 1`. Invoked in `thm_1_3_small_points`.
   - **Strict 1D-only Vojta separation:** `thm_1_2_part1_s_integral_1D` takes only `Vojta1DHyp` among Vojta premises (zero reference to `VojtaProductHyp` or Theorems 1.3–1.4), alongside the explicit early proximity (`≤ 3|S|`), contact, field/descent, and error-budget fields of `SIntegral1DModel`.
2. **Unformalized arithmetic-dynamics bridges inside the conditional model structures:**
   - The `13` `PROVED-GIVEN` rows are explicit conditional deductions from the named structures in `DynSUnits/Defs/Inputs.lean`, pointwise bounds (`thm_1_5_part1_split`), and `DynSUnits/Defs/Core.lean` (`SkewTowerStep` for `thm_1_5_part2_skew_step` and `thm_1_5_part3_tri_aff_step`). The `Inputs.lean` structures encapsulate unformalized arithmetic-geometry bridges (Weil/canonical height comparison Prop. 3.1, moduli-height comparison Prop. 2.1, bad-prime/minimal-resultant sum Lem. 3.2, minor-height interpolation bound Prop. 3.3, evaluation-determinant collision bound Prop. 4.2, row-wise Hadamard discriminant bound Lem. A.1, Northcott counting bound, affine/projective proximity matrix estimates, and elliptic twist height/discriminant bounds) while Lean proves the paper's core combinatorial, algebraic, probabilistic, amplification, induction, and descent deductions in full.
   - All numeric constants (`c_d`, `B_eff_formula`, `ell_param`, `kappa_eff`, `kappa_ell_formula`, `g_late`, `C_eff_coset`, `C_int_formula`, `g_ppd`, `N_eff_ppd`, `B_skew`, `B_aff`, `B_proj`) are pinned to explicit closed-form formulas in `Core.lean`; the Lean formalization establishes these conditional numerical bounds (not a separate Turing-machine/computability proof of a uniform terminating algorithm for the external Vojta inputs).
3. **Exact scope of the `25` unconditional rows in `CLAIM_MAP.tsv`:**
   - `8` rows (`NV_1`–`NV_8`) are non-arithmetic toy consistency witnesses showing that all 8 interface structures in `DynSUnits/Defs/Inputs.lean` are inhabited (they do not cover `Core.SkewTowerStep`).
   - `A2_plucker` verifies the polynomial Plücker identities (`β_i (P ∧ Q) = P_i (β ∧ Q) - Q_i (β ∧ P)`).
   - `P63_rigid`, `T11_sunit`, `T12_1n`, and `T15_3b` prove the exact algebraic/arithmetic/combinatorial implications recorded in `CLAIM_MAP.tsv`.
   - `R71_sharp` and `R67_sharp` verify the concrete nonexceptionality and skew-product sharpness examples over `ℚ`.

## Proof details
- In `thm_1_3_small_points`, `ell_param d := max 5 (800 * d * (C_param d + 1) * A_d d)` provides an explicit closed-form choice satisfying `(2(d-1)ℓC + 2dℓ)/(d^ℓ - 1) ≤ a/200` via `2^ℓ - 1 ≥ ℓ^2` for `ℓ ≥ 5`.
- In `thm_probabilistic_row_sparsification`, the Bernoulli sampling over `I₀` at probability `p = 1/(4t)` is formalized via exact finite sums over `I₀.powerset` with weights `p^|J| (1-p)^(|I₀| - |J|)`.
- In `thm_1_2_part1_s_integral_1D`, Step 2 proves the weak inequality `early.card ≤ 3 * |S|` (from `k B ≤ k B / 4 + 2 B |S|` with `B > 0`), which suffices for `C_int_formula`.
- In `thm_1_2_part2_ppd`, both Case 1 (short-return exclusion for `n - g ≤ j < n`) and Case 2 (terminal contact + cycle exclusion for `j ≤ n - k` + intermediate exclusion for `n - k < j < n`) are derived directly in Lean from good-reduction congruence propagation (`congE_map`) and `Vojta1DHyp.vojta_3mk` at `η = 1`.
