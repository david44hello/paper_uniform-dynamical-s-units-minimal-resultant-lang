/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DynSUnits.Defs.Core
public import DynSUnits.Defs.Inputs
import DynSUnits.Proofs.Depth5Preimages
import DynSUnits.Proofs.AlgebraicCores
import DynSUnits.Proofs.CosetsAndSIntegral
import DynSUnits.Proofs.UniformBounds
import DynSUnits.Proofs.HigherDim
import DynSUnits.Proofs.Witnesses

@[expose] public section

/-!
# Paper Statements

Public theorem interface mapping the main theorems, corollaries, propositions, lemmas,
sharpness remarks, and non-vacuity witnesses of the paper.
-/

namespace DynSUnits

/-! ### Part I: Unconditional Pure-Mathlib Core Engines & Auxiliary Lemmas -/

/-- **Lemma A.3(1):** For any surjective `f : α → α` with at most two singleton fibers
and any nonexceptional `β`, `f^{-5}(β)` contains three pairwise distinct points. -/
theorem lem_depth5_three_preimages {α : Type*} (f : α → α)
    (hsurj : Function.Surjective f) (hrh : AtMostTwoSingletonFibers f)
    (β : α) (hβ : IsNonExceptional f β) :
    ∃ θ₁ θ₂ θ₃ : α, θ₁ ≠ θ₂ ∧ θ₁ ≠ θ₃ ∧ θ₂ ≠ θ₃ ∧
      f^[5] θ₁ = β ∧ f^[5] θ₂ = β ∧ f^[5] θ₃ = β :=
  TrackB.lem_depth5_three_preimages f hsurj hrh β hβ

/-- **Lemma A.3(2):** If `β` is nonexceptional and periodic of exact period `p ≥ 1`, there
exist `r ∈ {1, 2, 3}` with `r ≤ p`, an off-cycle `a ∈ f^{-r}(β) \ Cycle(β)` with
`f^[m](a) ≠ β` for `0 ≤ m < r`, and three distinct `θ₁, θ₂, θ₃ ∈ f^{-5}(a)` avoiding
`Cycle(β)` and avoiding `β` along `0 ≤ m < r + 5`. -/
theorem lem_depth5_periodic_off_cycle {α : Type*} (f : α → α)
    (hsurj : Function.Surjective f) (hrh : AtMostTwoSingletonFibers f)
    (β : α) (hβ : IsNonExceptional f β) {p : ℕ} (hp : HasExactPeriod f β p) :
    ∃ (r : ℕ) (a θ₁ θ₂ θ₃ : α),
      1 ≤ r ∧ r ≤ 3 ∧ r ≤ p ∧
      f^[r] a = β ∧ a ∉ periodicCycle f β p ∧ (∀ m < r, f^[m] a ≠ β) ∧
      θ₁ ≠ θ₂ ∧ θ₁ ≠ θ₃ ∧ θ₂ ≠ θ₃ ∧
      f^[5] θ₁ = a ∧ f^[5] θ₂ = a ∧ f^[5] θ₃ = a ∧
      θ₁ ∉ periodicCycle f β p ∧ θ₂ ∉ periodicCycle f β p ∧ θ₃ ∉ periodicCycle f β p ∧
      (∀ m < r + 5, f^[m] θ₁ ≠ β ∧ f^[m] θ₂ ≠ β ∧ f^[m] θ₃ ≠ β) :=
  TrackB.lem_depth5_periodic_off_cycle f hsurj hrh β hβ hp

/-- **Proposition 7.2 Step 2 sign-cancellation inequality:**
`∑ |c a| - |∑ c a| ≤ ∑_{a ≠ b} min |c a| |c b|`. -/
theorem lem_sign_cancellation {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) :
    s.sum (fun a => |c a|) - |s.sum c| ≤
      s.sum (fun a => (s.erase a).sum (fun b => min |c a| |c b|)) :=
  TrackB.lem_sign_cancellation s c

/-- **Proposition 7.2 Step 3 probabilistic row sparsification & linear independence:**
Exact finite Bernoulli powerset method (`p = 1 / (4t)`) producing a deterministic subset
`J₂ ⊆ earlySet` of size `|J₂| ≥ p * k / 8` whose columns of `W` are `ℝ`-linearly independent. -/
theorem thm_probabilistic_row_sparsification {RowIdx ColIdx : Type*}
    [DecidableEq RowIdx] [DecidableEq ColIdx]
    (rows : Finset RowIdx) (earlySet : Finset ColIdx)
    (W V : RowIdx → ColIdx → ℝ)
    (t : ℕ) (ht : 1 ≤ t) (B : ℝ) (hB : 0 < B)
    (hk : 10000 * t ^ 2 ≤ earlySet.card)
    (hrow_supp : ∀ v ∈ rows, (earlySet.filter fun i => V v i ≠ 0).card ≤ 2 * t)
    (hW_V : (earlySet.sum fun i => rows.sum fun v => |W v i - V v i|) ≤
      2 * (t : ℝ) * (earlySet.card : ℝ) * delta_early t * B)
    (hI0 : (earlySet.filter fun i => B / 2 ≤ rows.sum fun v => |V v i|).card * 4 ≥
      3 * earlySet.card) :
    ∃ J₂ : Finset ColIdx, J₂ ⊆ earlySet ∧
      p_early t * (earlySet.card : ℝ) / 8 ≤ (J₂.card : ℝ) ∧
      LinearIndependent ℝ (fun i : J₂ => fun v : rows => W v i.val) :=
  TrackB.thm_probabilistic_row_sparsification rows earlySet W V t ht B hB hk hrow_supp hW_V hI0

/-- **Proposition 7.3 upper-triangular valuation minor rank lemma:**
Any `L × L` real upper-triangular matrix (`M a b = 0` for `b < a`) with nonzero diagonal
(`M a a ≠ 0`) has linearly independent columns. -/
theorem lem_upper_triangular_rank {L : ℕ} (M : Fin L → Fin L → ℝ)
    (hdiag : ∀ a : Fin L, M a a ≠ 0)
    (hupper : ∀ a b : Fin L, b < a → M a b = 0) :
    LinearIndependent ℝ (fun b : Fin L => fun a : Fin L => M a b) :=
  TrackB.lem_upper_triangular_rank M hdiag hupper

/-- **Theorem 1.3 multivariate polynomial grid non-vanishing:**
If `P : MvPolynomial (Fin m) ℚ` is nonzero of total degree `≤ Δ` and `X ⊆ E` (`CharZero E`)
has `Δ < X.card`, then there exists `t : Fin m → E` with `∀ j, t j ∈ X` and `aeval t P ≠ 0`. -/
theorem lem_mvpoly_grid_nonvanishing {E : Type*} [Field E] [CharZero E] [DecidableEq E]
    {m Δ : ℕ} (P : MvPolynomial (Fin m) ℚ) (hP : P ≠ 0) (hdeg : P.totalDegree ≤ Δ)
    (X : Finset E) (hX : Δ < X.card) :
    ∃ t : Fin m → E, (∀ j, t j ∈ X) ∧ MvPolynomial.aeval t P ≠ 0 :=
  TrackB.lem_mvpoly_grid_nonvanishing P hP hdeg X hX

/-- **Lemma 6.5 (Infinite-order Möbius transformations):**
Every projectively infinite-order `g ∈ GL(2, K)` over an algebraically closed field `K` of
characteristic `0` has at most `2` preperiodic points in `P1 K`. -/
theorem lem_mobius_infinite_order {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] (g : Matrix.GeneralLinearGroup (Fin 2) K)
    (hinf : ∀ n : ℕ, 0 < n → ∀ c : K, (g ^ n).val ≠ c • (1 : Matrix (Fin 2) (Fin 2) K)) :
    ∀ x₁ x₂ x₃ : P1 K,
      IsPrePer (mobiusAct g) x₁ →
      IsPrePer (mobiusAct g) x₂ →
      IsPrePer (mobiusAct g) x₃ →
      x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ :=
  TrackB.lem_mobius_infinite_order g hinf

/-- **Lemma A.2(3) Plücker polynomial identities:**
`β_i (P ∧ Q) = P_i (β ∧ Q) - Q_i (β ∧ P)` for `i ∈ {0, 1}`. -/
theorem lem_plucker_proximity {K : Type*} [CommRing K]
    (P₀ P₁ Q₀ Q₁ β₀ β₁ : K) :
    β₀ * (P₀ * Q₁ - P₁ * Q₀) = P₀ * (β₀ * Q₁ - β₁ * Q₀) - Q₀ * (β₀ * P₁ - β₁ * P₀) ∧
    β₁ * (P₀ * Q₁ - P₁ * Q₀) = P₁ * (β₀ * Q₁ - β₁ * Q₀) - Q₁ * (β₀ * P₁ - β₁ * P₀) :=
  TrackB.lem_plucker_proximity P₀ P₁ Q₀ Q₁ β₀ β₁

/-- **Corollary 5.3 algebraic Lattès & twist-model identities:**
Verifies the Lattès numerator `(3 e₁^2 + A)^2`, the scaled root relations
`b₁ = -(1 + λ)/3`, `A/δ² = b₁ b₂ + b₁ b₃ + b₂ b₃`, `B/δ³ = -b₁ b₂ b₃`, and the `K`-twist
rescaling identities `v₀^2 = δ Y / X^2`, `A / v₀^4 = (A/δ²)(X^4/Y^2)`,
`B / v₀^6 = (B/δ³)(X^6/Y^3)`. -/
theorem lem_lattes_algebraic_identities {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (A B e₁ e₂ e₃ xQ yQ : K)
    (hsum : e₁ + e₂ + e₃ = 0)
    (hA : A = e₁ * e₂ + e₁ * e₃ + e₂ * e₃)
    (hB : B = -(e₁ * e₂ * e₃))
    (hδ : e₂ - e₁ ≠ 0)
    (hxQ : xQ ≠ 0) (hyQ : yQ ≠ 0) :
    (e₁ ^ 4 - 2 * A * e₁ ^ 2 - 8 * B * e₁ + A ^ 2 = (3 * e₁ ^ 2 + A) ^ 2) ∧
    (let δ := e₂ - e₁
     let lam := (e₃ - e₁) / δ
     let b₁ := e₁ / δ
     let b₂ := e₂ / δ
     let b₃ := e₃ / δ
     let X := xQ / δ
     let Y := yQ ^ 2 / δ ^ 3
     let v₀ := yQ / xQ
     b₁ = -(1 + lam) / 3 ∧
     A / δ ^ 2 = b₁ * b₂ + b₁ * b₃ + b₂ * b₃ ∧
     B / δ ^ 3 = -(b₁ * b₂ * b₃) ∧
     v₀ ^ 2 = δ * Y / X ^ 2 ∧
     A / v₀ ^ 4 = (A / δ ^ 2) * (X ^ 4 / Y ^ 2) ∧
     B / v₀ ^ 6 = (B / δ ^ 3) * (X ^ 6 / Y ^ 3)) :=
  TrackB.lem_lattes_algebraic_identities h2 h3 A B e₁ e₂ e₃ xQ yQ hsum hA hB hδ hxQ hyQ

/-- **Proposition 3.3 `k`-smallest selection:**
If `∑_{P ∈ T} g(P) ≤ (#T) * B_avg` with `k ≤ #T`, there exists `S ⊆ T` of size `k` with
`∑_{P ∈ S} g(P) ≤ k * B_avg`. -/
theorem lem_prop_interp_k_smallest {Pt : Type*} [DecidableEq Pt]
    (T : Finset Pt) (g : Pt → ℝ) (k : ℕ) (hk : k ≤ T.card) (B_avg : ℝ)
    (havg : T.sum g ≤ (T.card : ℝ) * B_avg) :
    ∃ S : Finset Pt, S ⊆ T ∧ S.card = k ∧ S.sum g ≤ (k : ℝ) * B_avg :=
  TrackA.lem_prop_interp_k_smallest_proved T g k hk B_avg havg

/-- **Proposition 4.2 geometric telescoping identity:**
`(d - 1) * ∑_{j < ℓ} d^j = d^ℓ - 1`. -/
theorem lem_prop_det_telescoping (d ℓ : ℕ) (hd : 2 ≤ d) :
    (d - 1) * ((Finset.range ℓ).sum fun j => d ^ j) = d ^ ℓ - 1 :=
  TrackA.lem_prop_det_telescoping_proved d ℓ hd

/-- **Remark 7.1 nonexceptionality witness:**
For `z ↦ z^d` (`d ≥ 2`) on `ℚ`, `0` is exceptional and every iterate of `2` is a power of `2`. -/
theorem rem_coset_sharpness (d : ℕ) (hd : 2 ≤ d) :
    IsExceptional (fun z : ℚ => z ^ d) 0 ∧
    ∀ n : ℕ, ∃ e : ℕ, ((fun z : ℚ => z ^ d)^[n] 2) = (2 : ℚ) ^ e :=
  TrackB.rem_coset_sharpness d hd

/-- **Remark 6.7 sharpness examples:**
`(x^2, (x+1) y^2)` makes every `(-1, y)` preperiodic, and `(x^2, y + x y^2)` fixes every `(0, y)`. -/
theorem rem_skew_sharpness :
    (∀ y : ℚ, IsPrePer (fun p : ℚ × ℚ => (p.1 ^ 2, (p.1 + 1) * p.2 ^ 2)) (-1, y)) ∧
    (∀ y : ℚ, IsPrePer (fun p : ℚ × ℚ => (p.1 ^ 2, p.2 + p.1 * p.2 ^ 2)) (0, y)) :=
  TrackB.rem_skew_sharpness

/-! ### Part II: Consistency (Non-Vacuity) Witnesses for Explicit Input Interfaces -/

theorem nv_vojta1D : Nonempty (Vojta1DHyp Unit Unit) := TrackA.nv_vojta1D_proved
theorem nv_vojtaProduct : Nonempty (VojtaProductHyp ℚ) := TrackA.nv_vojtaProduct_proved
theorem nv_rationalMapModel : Nonempty (RationalMapModel Unit ℚ) := TrackA.nv_rationalMapModel_proved
theorem nv_boundedDegreeUnion : Nonempty (BoundedDegreeUnionModel Unit) := TrackA.nv_boundedDegreeUnion_proved
theorem nv_ellipticLattes : Nonempty (EllipticLattesModel Unit Unit) := TrackA.nv_ellipticLattes_proved
theorem nv_cosetOrbit : Nonempty (CosetOrbitModel ℤ Unit Unit Unit Unit) := TrackA.nv_cosetOrbit_proved
theorem nv_sIntegral1D : Nonempty (SIntegral1DModel ℤ Unit Unit Unit) := TrackA.nv_sIntegral1D_proved
theorem nv_ppdModel : Nonempty (PPDModel ℤ Unit Unit Unit Unit) := TrackA.nv_ppdModel_proved

/-! ### Part III: Main Theorems 1.3 & 1.4 -/

/-- **Theorem 1.3 (Small-points bound with `D`-independent threshold `c_d > 0`):**
Any finite set `T` of points with `h_hat(P) ≤ c_d * M` satisfies `#T ≤ B_eff_formula`. -/
theorem thm_1_3_small_points {Pt E : Type*} [DecidableEq Pt] [Field E] [CharZero E]
    (M : RationalMapModel Pt E) :
    0 < c_d M.d ∧
    let B_eff := B_eff_formula M.d M.D (M.d ^ ell_param M.d)
      (M.vojta.Delta (m_amp M.d M.D) M.D)
      (M.vojta.C_V0 (m_amp M.d M.D) M.D)
    1 ≤ B_eff ∧
    ∀ T : Finset Pt, (∀ P ∈ T, M.h_hat P ≤ c_d M.d * M.M) → T.card ≤ B_eff :=
  TrackA.thm_1_3_small_points_proved (fun P hP hdeg X hX => by
    classical exact TrackB.lem_mvpoly_grid_nonvanishing P hP hdeg X hX) M

/-- **Theorem 1.3 Corollary (Preperiodic uniform boundedness):**
Any finite set `T` of preperiodic points satisfies `#T ≤ B_eff`. -/
theorem thm_1_3_preper {Pt E : Type*} [DecidableEq Pt] [Field E] [CharZero E]
    (M : RationalMapModel Pt E) (B_eff : ℕ)
    (hsmall : ∀ T : Finset Pt, (∀ P ∈ T, M.h_hat P ≤ c_d M.d * M.M) → T.card ≤ B_eff) :
    ∀ T : Finset Pt, (∀ P ∈ T, IsPrePer M.f P) → T.card ≤ B_eff :=
  TrackA.thm_1_3_preper_proved M B_eff hsmall

/-- **Theorem 1.4(1) (Twist-sensitive minimal-resultant Dynamical Lang):**
Every wandering point `P` satisfies
`h_hat(P) > κ_eff * M ≥ κ'_eff * max(1, h_mod, logNormR)`. -/
theorem thm_1_4_part1_dynamical_lang {Pt E : Type*} [DecidableEq Pt] [Field E] [CharZero E]
    (M : RationalMapModel Pt E) (B_eff : ℕ)
    (hsmall : ∀ T : Finset Pt, (∀ P ∈ T, M.h_hat P ≤ c_d M.d * M.M) → T.card ≤ B_eff) :
    0 < kappa_eff M.d B_eff ∧
    let κ' := kappa_eff M.d B_eff / max M.C_mod ((M.D : ℝ) * (J_param M.d : ℝ))
    0 < κ' ∧
    ∀ P : Pt, IsWandering M.f P →
      kappa_eff M.d B_eff * M.M < M.h_hat P ∧
      κ' * max 1 (max M.h_mod M.logNormR) ≤ kappa_eff M.d B_eff * M.M :=
  TrackA.thm_1_4_part1_dynamical_lang_proved M B_eff hsmall

/-- **Theorem 1.4(2) / Corollary 5.1 (Bounded-degree union small points):**
Every qualifying point is preperiodic and the sample size is at most `unionRootCount d Be`. -/
theorem thm_1_4_part2_bounded_degree_union {Pt : Type*} [DecidableEq Pt]
    (U : BoundedDegreeUnionModel Pt) :
    (∀ P ∈ U.qualifying, IsPrePer U.f P) ∧
    U.qualifying.card ≤ unionRootCount U.d U.Be :=
  TrackA.thm_1_4_part2_bounded_degree_union_proved U

/-- **Theorem 1.4(3) / Corollary 5.3 (Lattès torsion & Lang--Silverman comparison):**
Every finite set `S` of torsion points satisfies `#S ≤ 2 * B4`, and every non-torsion `P`
satisfies `kappa_ell_formula * max(1, h_j, logNormD) ≤ h_hat_E P`. -/
theorem thm_1_4_part3_lattes {EPt Pt : Type*} [DecidableEq EPt] [DecidableEq Pt]
    (L : EllipticLattesModel EPt Pt) :
    (∀ S : Finset EPt, (∀ P ∈ S, L.isTorsion P) → S.card ≤ 2 * L.B4) ∧
    0 < kappa_ell_formula L.D L.B4 L.C_j L.C_disc ∧
    ∀ P : EPt, ¬ L.isTorsion P →
      kappa_ell_formula L.D L.B4 L.C_j L.C_disc * max 1 (max L.h_j L.logNormD) ≤ L.h_hat_E P :=
  TrackA.thm_1_4_part3_lattes_proved L

/-! ### Part IV: Main Theorem 1.5 (Higher-Dimensional Uniformity) -/

/-- **Theorem 1.5(1) / Proposition 6.1 (Split rational maps & factorwise Dynamical Lang):**
(1) `PrePer(Φ)` equals the coordinatewise product, bounded by `∏ B_i`;
(2) Any wandering `P` has a wandering coordinate, and for EVERY wandering coordinate `i`,
    `κ_i M_i < h_hat_Φ(P)`; when all coordinates wander (`N > 0`), `∑ κ_i M_i < h_hat_Φ(P)`. -/
theorem thm_1_5_part1_split {α : Type*} [DecidableEq α] {N : ℕ}
    (fs : Fin N → (α → α))
    (B : Fin N → ℕ) (preperSets : Fin N → Finset α)
    (hpreper_mem : ∀ i x, IsPrePer (fs i) x → x ∈ preperSets i)
    (hpreper_card : ∀ i, (preperSets i).card ≤ B i)
    (h_hat : Fin N → α → ℝ) (hh_nonneg : ∀ i x, 0 ≤ h_hat i x)
    (κ M : Fin N → ℝ)
    (hdl : ∀ i x, IsWandering (fs i) x → κ i * M i < h_hat i x) :
    (∀ P : Fin N → α, IsPrePer (SplitMap fs) P ↔ ∀ i, IsPrePer (fs i) (P i)) ∧
    (∀ S : Finset (Fin N → α), (∀ P ∈ S, IsPrePer (SplitMap fs) P) →
      S.card ≤ Finset.univ.prod B) ∧
    (∀ P : Fin N → α, IsWandering (SplitMap fs) P →
      (∃ i, IsWandering (fs i) (P i)) ∧
      (∀ i, IsWandering (fs i) (P i) →
        κ i * M i < Finset.univ.sum (fun j => h_hat j (P j)))) ∧
    (∀ P : Fin N → α, (∀ i, IsWandering (fs i) (P i)) → 0 < N →
      Finset.univ.sum (fun i => κ i * M i) < Finset.univ.sum (fun i => h_hat i (P i))) :=
  TrackA.thm_1_5_part1_split_proved fs B preperSets hpreper_mem hpreper_card h_hat hh_nonneg κ M hdl

/-- **Proposition 6.3 (Skew rigidity degree cancellation):**
`2 * e * a = 0` with `e ≥ 1` forces `a = 0`. -/
theorem prop_6_3_skew_rigidity (a e : ℕ) (he : 1 ≤ e) (hres : 2 * e * a = 0) : a = 0 :=
  TrackA.prop_6_3_skew_rigidity_proved a e he hres

/-- **Theorem 1.5(2) / Theorem 6.6 (Non-degenerate triangular rational skew-product step):**
Given base bound `B_prev` on `baseND`, `#ndPair ≤ B_prev * dLast^(B_prev - 1) * max 2 maxReturn`. -/
theorem thm_1_5_part2_skew_step {Base Fiber : Type*} {dLast : ℕ} (hdLast : 1 ≤ dLast)
    (S : SkewTowerStep Base Fiber dLast) (B_prev : ℕ)
    (hbase_fin : S.baseND.Finite) (hbase_card : Set.ncard S.baseND ≤ B_prev)
    (maxReturn : ℕ)
    (hret : ∀ m, 2 ≤ m → m ≤ dLast ^ B_prev → S.returnBound m ≤ maxReturn) :
    S.ndPair.Finite ∧
    Set.ncard S.ndPair ≤ B_prev * dLast ^ (B_prev - 1) * max 2 maxReturn :=
  TrackA.thm_1_5_part2_skew_step_proved hdLast S B_prev hbase_fin hbase_card maxReturn hret

/-- **Theorem 1.5(3) / Theorem 6.8(1) (Affine triangular polynomial inductive step):**
When every fiber return map has exact degree `dLast ^ k ≥ 2` (`1 ≤ k ≤ B_prev`),
`#ndPair ≤ B_prev * dLast^(B_prev - 1) * sup_{1 ≤ k ≤ B_prev} Beff(dLast^k)`. -/
theorem thm_1_5_part3_tri_aff_step {Base Fiber : Type*} {dLast : ℕ} (hdLast : 2 ≤ dLast)
    (S : SkewTowerStep Base Fiber dLast) (B_prev : ℕ)
    (hbase_fin : S.baseND.Finite) (hbase_card : Set.ncard S.baseND ≤ B_prev)
    (hdeg_exact : ∀ b ∈ S.baseND, S.fiberDeg b = dLast)
    (Beff : ℕ → ℕ)
    (hret_exact : ∀ (b : Base), (∃ y : Fiber, (b, y) ∈ S.ndPair) →
      ∀ (j k : ℕ), 0 < k → S.baseMap^[j + k] b = S.baseMap^[j] b →
      let Rb : Fiber → Fiber := (List.range k).foldl
        (fun acc m => S.fiberMap (S.baseMap^[j + m] b) ∘ acc) id
      Set.ncard {w : Fiber | IsPrePer Rb w} ≤ Beff (dLast ^ k) ∧
      {w : Fiber | IsPrePer Rb w}.Finite) :
    S.ndPair.Finite ∧
    Set.ncard S.ndPair ≤
      B_prev * dLast ^ (B_prev - 1) *
        ((Finset.Icc 1 B_prev).image (fun k => Beff (dLast ^ k))).sup id :=
  TrackA.thm_1_5_part3_tri_aff_step_proved hdLast S B_prev hbase_fin hbase_card hdeg_exact Beff hret_exact

/-- **Theorem 1.5(3) / Theorem 6.8(2) (Projective triangular diagonal nonvanishing & stratum sum):**
(1) Diagonal nonvanishing: a triangular homogeneous tuple with nonzero diagonal `a_i X_i^d`
    vanishes only at `0`;
(2) Stratum summation: summing stratum bounds `≤ B_aff` plus `1` gives `≤ B_proj`. -/
theorem thm_1_5_part3_tri_proj {K : Type*} [Field K] {N d : ℕ} (hd : 2 ≤ d)
    (a : Fin (N + 1) → K) (ha : ∀ i, a i ≠ 0)
    (F : Fin (N + 1) → (Fin (N + 1) → K) → K)
    (hdiag : ∀ (i : Fin (N + 1)) (X : Fin (N + 1) → K),
      (∀ j < i, X j = 0) → F i X = a i * (X i) ^ d)
    (Beff : ℕ → ℕ → ℕ) (D : ℕ)
    (strataPrePer : Fin (N + 1) → ℕ)
    (hstrata_last : strataPrePer (Fin.last N) ≤ 1)
    (hstrata_aff : ∀ r : Fin N,
      strataPrePer r.castSucc ≤ B_aff Beff D (N - 1 - r.val) (fun _ => d)) :
    (∀ X : Fin (N + 1) → K, (∀ i, F i X = 0) → X = 0) ∧
    Finset.univ.sum strataPrePer ≤ B_proj Beff d D N :=
  TrackA.thm_1_5_part3_tri_proj_proved hd a ha F hdiag Beff D strataPrePer hstrata_last hstrata_aff

/-! ### Part V: Main Theorem 1.1 (Linear-in-Rank Cosets & S-Units) -/

/-- **Proposition 7.2 (Early-hit bound):**
`#earlyHits ≤ max (10^4 * t^2) (32 * t * (r + 2))`. -/
theorem prop_7_2_early_hits {Pt AlgVal FieldObj RowIdx PlaceIdx : Type*}
    [DecidableEq Pt] [DecidableEq RowIdx] [DecidableEq PlaceIdx]
    (M : CosetOrbitModel Pt AlgVal FieldObj RowIdx PlaceIdx) :
    (M.hitIndices.filter fun n =>
      (M.d : ℝ) ^ n * M.u ≤ delta_early M.t * M.B / (2 * M.A)).card ≤
      max (10000 * M.t ^ 2) (32 * M.t * (M.r + 2)) :=
  TrackB.prop_7_2_early_hits M

/-- **Proposition 7.3 (Late-hit bound):**
Via `lem_depth5_three_preimages`, `vojta1D.vojta_3mk` at `η = 1`, and `lem_upper_triangular_rank`,
`#lateHits ≤ g_late * (r + 1)`. -/
theorem prop_7_3_late_hits {Pt AlgVal FieldObj RowIdx PlaceIdx : Type*}
    [DecidableEq Pt] [DecidableEq RowIdx] [DecidableEq PlaceIdx]
    (M : CosetOrbitModel Pt AlgVal FieldObj RowIdx PlaceIdx) :
    1 ≤ g_late M.d M.C2 ∧
    (M.hitIndices.filter fun n =>
      5 ≤ n ∧ 4 * (M.d : ℝ) ^ 5 * (1 + M.C1) * (M.B + M.u) ≤ (M.d : ℝ) ^ n * M.u).card ≤
      g_late M.d M.C2 * (M.r + 1) :=
  TrackB.prop_7_3_late_hits M

/-- **Theorem 1.1 (Linear-in-rank multiplicative coset hits along rational-map orbits):**
With `C_eff := C_eff_coset M.d M.t M.B_preper M.A M.C1 M.C2`, bounds both wandering hits
(finite hits + at most 1 hit at infinity) and preperiodic orbits (`≤ B_preper`) by
`C_eff * (1 + r)`. -/
theorem thm_1_1_coset_hits {Pt AlgVal FieldObj RowIdx PlaceIdx : Type*}
    [DecidableEq Pt] [DecidableEq RowIdx] [DecidableEq PlaceIdx]
    (M : CosetOrbitModel Pt AlgVal FieldObj RowIdx PlaceIdx) :
    let C_eff := C_eff_coset M.d M.t M.B_preper M.A M.C1 M.C2
    1 ≤ C_eff ∧
    M.hitIndices.card + 1 ≤ C_eff * (1 + M.r) ∧
    M.B_preper ≤ C_eff * (1 + M.r) :=
  TrackB.thm_1_1_coset_hits M

/-- **Theorem 1.1 `S`-Unit Arithmetic Specialization:**
Substituting `r = s - 1` (`s ≥ 1`) gives `C_eff d t D * s`, and at `t = 1, D = 2s` gives
`C_eff d 1 (2s) * s`. -/
theorem thm_1_1_s_unit_cor (C_eff : ℕ → ℕ → ℕ → ℕ) (d t D s hits : ℕ)
    (hs : 1 ≤ s) (hbound : hits ≤ C_eff d t D * (1 + (s - 1))) :
    hits ≤ C_eff d t D * s ∧
    (t = 1 → D = 2 * s → hits ≤ (C_eff d 1 (2 * s) * s)) :=
  TrackB.thm_1_1_s_unit_cor C_eff d t D s hits hs hbound

/-! ### Part VI: Main Theorem 1.2 (1D-Only Relative S-Integrality & PPD) -/

/-- **Theorem 1.2(1) (1D-only linear-in-`|S|` relative `S`-integrality):**
Uses only `Vojta1DHyp` (invoked at `η = 1`) among Vojta premises (zero dependence on
higher-dimensional Vojta), together with `lem_depth5_three_preimages` and the explicit early
proximity, contact, field/descent, and error-budget fields of `SIntegral1DModel`. -/
theorem thm_1_2_part1_s_integral_1D {Pt AlgVal FieldObj PlaceE : Type*}
    [DecidableEq Pt] [DecidableEq PlaceE]
    (M : SIntegral1DModel Pt AlgVal FieldObj PlaceE) :
    1 ≤ C_int_formula M.d M.D M.C6 ∧
    (M.sIntIndices.card : ℝ) ≤
      logdPlus M.d ((1 + M.h_coeff) / M.u) + (C_int_formula M.d M.D M.C6 : ℝ) * (M.S_card : ℝ) :=
  TrackB.thm_1_2_part1_s_integral_1D M

/-- **Theorem 1.2(1) Normalized-Model Log Elimination:**
Given `h_coeff ≤ C0 * M_scale` and `κ * M_scale < u`, eliminates `log_d^+((1 + h_coeff)/u)`
into `(⌈log_d^+((1 + C0)/κ)⌉ + C_int) * |S|`. -/
theorem thm_1_2_part1_normalized (d S_card hits C_int : ℕ) (hd : 2 ≤ d) (hS : 1 ≤ S_card)
    (h_coeff M_scale u C0 κ : ℝ)
    (hM : 1 ≤ M_scale) (hC0 : 0 ≤ C0) (hκ : 0 < κ) (hu : κ * M_scale < u)
    (hnorm : h_coeff ≤ C0 * M_scale)
    (h1D : (hits : ℝ) ≤ logdPlus d ((1 + h_coeff) / u) + (C_int : ℝ) * (S_card : ℝ)) :
    (hits : ℝ) ≤ (Nat.ceil (logdPlus d ((1 + C0) / κ)) + C_int : ℝ) * (S_card : ℝ) :=
  TrackB.thm_1_2_part1_normalized d S_card hits C_int hd hS h_coeff M_scale u C0 κ hM hC0 hκ hu hnorm h1D

/-- **Theorem 1.2(2) (Primitive prime divisors for non-periodic and periodic targets):**
Applies `lem_depth5_three_preimages` (Case 1) or `lem_depth5_periodic_off_cycle` (Case 2),
invokes `vojta1D.vojta_3mk` at `η = 1`, derives terminal contact and primitivity via
good-reduction congruence propagation, and descends the primitive good place to `K`. -/
theorem thm_1_2_part2_ppd {Pt AlgVal FieldObj PlaceE PlaceK : Type*}
    [DecidableEq Pt] [DecidableEq PlaceE] [DecidableEq PlaceK]
    (M : PPDModel Pt AlgVal FieldObj PlaceE PlaceK) :
    ∀ n ≥ N_eff_ppd M.d M.C11 M.C10 M.C14, M.f^[n] M.x ≠ M.β →
      ∃ v : PlaceK, M.isGoodK v ∧ M.congK v (M.f^[n] M.x) M.β ∧
        ∀ j < n, M.f^[j] M.x ≠ M.β → ¬ M.congK v (M.f^[j] M.x) M.β :=
  TrackB.thm_1_2_part2_ppd M

end DynSUnits
