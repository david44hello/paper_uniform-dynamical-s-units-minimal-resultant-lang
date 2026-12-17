/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-!
# Core Definitions and Exact Paper Parameters

Pure-Mathlib definitions for the uniform dynamical S-unit and minimal-resultant
Dynamical Lang formalization:
- Explicit parameters (`factProd`, `C_param`, `J_param`, `k_param`, `A_d`, `a_param`, `c_d`,
  `L_param`, `rho_param`, `C_star`, `m_amp`, `ell_param`, `B_eff_formula`, `kappa_eff`,
  `kappa_ell_formula`, `unionRootCount`, `B_skew`, `B_aff`, `B_proj`, `p_early`, `delta_early`,
  `g_late`, `C_eff_coset`, `C_int_formula`, `g_ppd`, `N_eff_ppd`, `logdPlus`).
- Orbits, preperiodicity, wandering, exact period, backward orbits, nonexceptionality, and
  the Riemann--Hurwitz singleton-fiber condition.
- Split maps, Möbius transformations on `P1 K`, and non-degenerate skew-product towers.
-/

namespace DynSUnits

/-! ### Explicit paper constants -/

/-- Factorial product `F(r) = r!`. -/
def factProd (r : ℕ) : ℕ := Nat.factorial r

/-- Height comparison constant `C(d) = 2d + F(2d)`. -/
def C_param (d : ℕ) : ℕ := 2 * d + factProd (2 * d)

/-- Bad-prime budget constant `J(d) = 2d + 1 + F(2d)`. -/
def J_param (d : ℕ) : ℕ := 2 * d + 1 + factProd (2 * d)

/-- Interpolation sample size `k(d) = 2d + 1`. -/
def k_param (d : ℕ) : ℕ := 2 * d + 1

/-- Interpolation constant `A_d = 1 + 4 d k + F(k)`. -/
def A_d (d : ℕ) : ℕ := 1 + 4 * d * k_param d + factProd (k_param d)

/-- Cross-ratio average factor `a(d) = 1 / (2 A_d)`. -/
noncomputable def a_param (d : ℕ) : ℝ := 1 / (2 * (A_d d : ℝ))

/-- `D`-independent small-points threshold `c_d = a / (400 d)`. -/
noncomputable def c_d (d : ℕ) : ℝ := a_param d / (400 * (d : ℝ))

/-- Cross-ratio height multiplier `L(d) = 4(C(d) + 1) + 2`. -/
def L_param (d : ℕ) : ℕ := 4 * (C_param d + 1) + 2

/-- Good-quadruple proportion `ρ(d) = a / (8 L)`. -/
noncomputable def rho_param (d : ℕ) : ℝ := a_param d / (8 * (L_param d : ℝ))

/-- Discriminant multiplier `C_*(d, D) = D + 2 D (1 + D (C(d) + 1))`. -/
def C_star (d D : ℕ) : ℕ := D + 2 * D * (1 + D * (C_param d + 1))

/-- Product-amplification exponent `m(d, D)` satisfying `m a / 4 > C_* + J + 1`. -/
def m_amp (d D : ℕ) : ℕ := 8 * A_d d * (C_star d D + J_param d + 1) + 1

/-- Northcott height bound `H_0 = (C + 1) * max(2 A_d, C_{V,0})`. -/
def H0_param (d CV0 : ℕ) : ℕ := (C_param d + 1) * max (2 * A_d d) CV0

/-- Northcott coefficient bound `V = 2^D * 3^(D * H_0)`. -/
def V_param (d D CV0 : ℕ) : ℕ := 2 ^ D * 3 ^ (D * H0_param d CV0)

/-- Uniform bound `B_eff` from `(d, D, s, Δ, CV0)`. -/
noncomputable def B_eff_formula (d D s Δ CV0 : ℕ) : ℕ :=
  max (k_param d + s + 3 + Nat.ceil ((Δ : ℝ) / rho_param d))
      (1 + D * (2 * V_param d D CV0 + 1) ^ (D + 1))

/-- Dynamical Lang constant `κ_eff(d, B) = c_d * d^(-B)`. -/
noncomputable def kappa_eff (d B : ℕ) : ℝ := c_d d * ((d : ℝ) ^ B)⁻¹

/-- Bounded-degree union root-count sum `∑_{i=1}^{B_e} ∑_{j=0}^{i-1} (d^i + d^j)`. -/
def unionRootCount (d Be : ℕ) : ℕ :=
  (Finset.Icc 1 Be).sum fun i => (Finset.range i).sum fun j => d ^ i + d ^ j

/-- Early-hit sparsification probability `p = 1 / (4t)`. -/
noncomputable def p_early (t : ℕ) : ℝ := 1 / (4 * (t : ℝ))

/-- Early-hit height scale `δ = p / (10^4 t) = 1 / (4 * 10^4 * t^2)`. -/
noncomputable def delta_early (t : ℕ) : ℝ := p_early t / (10000 * (t : ℝ))

/-- Safe `log_d^+(x) = log(max(1, x)) / log(d)`. -/
noncomputable def logdPlus (d : ℕ) (x : ℝ) : ℝ :=
  Real.log (max 1 x) / Real.log (d : ℝ)

/-- Explicit `ℓ(d) ≥ 5` satisfying `(2(d-1)ℓC + 2dℓ) / (d^ℓ - 1) ≤ a(d) / 200`. -/
def ell_param (d : ℕ) : ℕ :=
  max 5 (800 * d * (C_param d + 1) * A_d d)

/-- Explicit `κ_eff^{ell}` constant for Lattès Lang--Silverman. -/
noncomputable def kappa_ell_formula (D B4 : ℕ) (C_j C_disc : ℝ) : ℝ :=
  min (kappa_eff 4 B4 / 2)
    (min (1 / (C_j * (2 / kappa_eff 4 B4 + 1)))
         (1 / ((D : ℝ) * C_disc * (2 / kappa_eff 4 B4 + 1))))

/-- Explicit spacing `g ≥ 1` with `2 C₂ / (d^g - 1) < 1 / (4 d^5)`. -/
noncomputable def g_late (d : ℕ) (C2 : ℝ) : ℕ :=
  Nat.ceil (8 * (d : ℝ) ^ 5 * C2) + 2

/-- Explicit linear-in-rank constant for Theorem 1.1 (wandering + preperiodic cap `B_preper`). -/
noncomputable def C_eff_coset (d t B_preper : ℕ) (A C1 C2 : ℝ) : ℕ :=
  max B_preper
    (6 + 10000 * t ^ 2 + 64 * t + g_late d C2 + 1 +
      Nat.ceil (logdPlus d (16 * A * (d : ℝ) ^ 5 * (1 + C1) / delta_early t)))

/-- Explicit linear-in-`|S|` constant for Theorem 1.2(1). -/
noncomputable def C_int_formula (d D : ℕ) (C6 : ℝ) : ℕ :=
  7 + Nat.ceil (logdPlus d (16 * ((C_param d : ℝ) + 2) * (4 * (d : ℝ) ^ 5 * (1 + C6)))) +
    3 + g_late d ((C_param d : ℝ) + 3) * (D * d ^ 15)

/-- Explicit spacing `g` for Theorem 1.2(2) Case 1. -/
noncomputable def g_ppd (d : ℕ) (C11 : ℝ) : ℕ :=
  max 1 (Nat.ceil (4 * (d : ℝ) ^ 5 * C11 / ((d : ℝ) - 1)) + 1)

/-- Explicit threshold `N_eff = max(N_1, N_2)` for Theorem 1.2(2). -/
noncomputable def N_eff_ppd (d : ℕ) (C11 : ℝ) (C10 : ℕ → ℝ) (C14 : ℝ) : ℕ :=
  let g := g_ppd d C11
  let N1 := max (max 5 g) (Nat.ceil (4 * (d : ℝ) ^ 5 * C10 g) + 1)
  let N2 := max 8 (Nat.ceil (2 * (d : ℝ) ^ 8 * C14) + 1)
  max N1 N2

/-! ### Higher-dimensional recursive bounds (Theorems 6.6 & 6.8) -/

/-- Recursive skew-product bound `B_N^skew(d_1, ..., d_N; D)`. -/
def B_skew (Beff : ℕ → ℕ → ℕ) (D : ℕ) : (N : ℕ) → (Fin (N + 1) → ℕ) → ℕ
  | 0, ds => Beff (ds 0) D
  | N + 1, ds =>
      let prev := B_skew Beff D N (fun i => ds i.castSucc)
      let dLast := ds (Fin.last (N + 1))
      let maxB := ((Finset.Icc 2 (dLast ^ prev)).image (fun m => Beff m D)).sup id
      prev * dLast ^ (prev - 1) * max 2 maxB

/-- Recursive affine triangular polynomial bound `B_N^aff(d_1, ..., d_N; D)`. -/
def B_aff (Beff : ℕ → ℕ → ℕ) (D : ℕ) : (N : ℕ) → (Fin (N + 1) → ℕ) → ℕ
  | 0, ds => Beff (ds 0) D
  | N + 1, ds =>
      let prev := B_aff Beff D N (fun i => ds i.castSucc)
      let dLast := ds (Fin.last (N + 1))
      let maxB := ((Finset.Icc 1 prev).image (fun k => Beff (dLast ^ k) D)).sup id
      prev * dLast ^ (prev - 1) * maxB

/-- Projective triangular polynomial bound `1 + ∑_{m=1}^N B_m^aff(d,...,d; D)`. -/
def B_proj (Beff : ℕ → ℕ → ℕ) (d D N : ℕ) : ℕ :=
  1 + (Finset.range N).sum fun m => B_aff Beff D m (fun _ => d)

/-! ### Orbit, preperiodicity, periodicity, and nonexceptionality -/

/-- Forward orbit `{f^[n] x : n ≥ 0}`. -/
def forwardOrbit {α : Type*} (f : α → α) (x : α) : Set α :=
  Set.range (fun n : ℕ => f^[n] x)

/-- `x` is preperiodic for `f` iff its forward orbit is finite. -/
def IsPrePer {α : Type*} (f : α → α) (x : α) : Prop :=
  (forwardOrbit f x).Finite

/-- `x` is wandering for `f` iff it is not preperiodic. -/
def IsWandering {α : Type*} (f : α → α) (x : α) : Prop :=
  ¬ IsPrePer f x

/-- `x` is periodic of exact period `p ≥ 1`. -/
def HasExactPeriod {α : Type*} (f : α → α) (x : α) (p : ℕ) : Prop :=
  0 < p ∧ f^[p] x = x ∧ ∀ m, 0 < m → m < p → f^[m] x ≠ x

/-- Periodic cycle `{f^[j] x : 0 ≤ j < p}`. -/
def periodicCycle {α : Type*} (f : α → α) (x : α) (p : ℕ) : Set α :=
  {y | ∃ j < p, f^[j] x = y}

/-- Iterated preimage `f^{-m}(β)`. -/
def preimageSet {α : Type*} (f : α → α) (m : ℕ) (β : α) : Set α :=
  {z | f^[m] z = β}

/-- Full backward orbit `⋃_{m ≥ 0} f^{-m}(β)`. -/
def backwardOrbit {α : Type*} (f : α → α) (β : α) : Set α :=
  ⋃ m : ℕ, preimageSet f m β

/-- `β` is exceptional for `f` iff its backward orbit is finite. -/
def IsExceptional {α : Type*} (f : α → α) (β : α) : Prop :=
  (backwardOrbit f β).Finite

/-- `β` is nonexceptional for `f` iff its backward orbit is infinite. -/
def IsNonExceptional {α : Type*} (f : α → α) (β : α) : Prop :=
  ¬ IsExceptional f β

/-- Riemann--Hurwitz singleton-fiber condition (used together with `Function.Surjective f`). -/
def AtMostTwoSingletonFibers {α : Type*} (f : α → α) : Prop :=
  ∀ w₁ w₂ w₃ : α,
    (f ⁻¹' {w₁}).Subsingleton →
    (f ⁻¹' {w₂}).Subsingleton →
    (f ⁻¹' {w₃}).Subsingleton →
    w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃

/-! ### Split maps, projective line, and skew-product tower step -/

/-- Split map `Φ = (f_1, ..., f_N)` acting coordinatewise on `Fin N → α`. -/
def SplitMap {α : Type*} {N : ℕ} (fs : Fin N → (α → α)) : (Fin N → α) → (Fin N → α) :=
  fun P i => fs i (P i)

/-- Projective line `P1 K = K ⊕ Unit` (`inl z` = affine `z`, `inr ()` = `∞`). -/
abbrev P1 (K : Type*) := K ⊕ Unit

/-- Action of `g ∈ GL(2, K)` as a Möbius transformation on `P1 K`. -/
noncomputable def mobiusAct {K : Type*} [Field K] [DecidableEq K]
    (g : Matrix.GeneralLinearGroup (Fin 2) K) : P1 K → P1 K
  | Sum.inl z =>
      let a := g.val 0 0; let b := g.val 0 1
      let c := g.val 1 0; let d := g.val 1 1
      if c * z + d = 0 then Sum.inr () else Sum.inl ((a * z + b) / (c * z + d))
  | Sum.inr () =>
      let a := g.val 0 0; let c := g.val 1 0
      if c = 0 then Sum.inr () else Sum.inl (a / c)

/-- Non-degenerate triangular rational skew-product tower step (Definition 6.4 & Theorem 6.6).
The return-map bound is required only for bases `b` supporting an `ndPair`, using bound `2`
at degree `1` (Lemma 6.5) and `returnBound degR` at degree `degR ≥ 2` (Theorem 1.3). -/
structure SkewTowerStep (Base Fiber : Type*) (dLast : ℕ) where
  baseMap : Base → Base
  baseND : Set Base
  baseND_closed : ∀ b ∈ baseND, baseMap b ∈ baseND
  baseND_preper : ∀ b ∈ baseND, IsPrePer baseMap b
  fiberMap : Base → Fiber → Fiber
  fiberDeg : Base → ℕ
  fiberDeg_bounds : ∀ b ∈ baseND, 1 ≤ fiberDeg b ∧ fiberDeg b ≤ dLast
  fiberMap_preimage_card : ∀ (b : Base), b ∈ baseND → ∀ y : Fiber,
    Set.ncard {z : Fiber | fiberMap b z = y} ≤ fiberDeg b ∧
    {z : Fiber | fiberMap b z = y}.Finite
  ndPair : Set (Base × Fiber)
  ndPair_proj : ∀ p ∈ ndPair, p.1 ∈ baseND
  ndPair_preper : ∀ p ∈ ndPair, IsPrePer (fun q : Base × Fiber => (baseMap q.1, fiberMap q.1 q.2)) p
  returnBound : ℕ → ℕ
  return_preper_bound : ∀ (b : Base), (∃ y : Fiber, (b, y) ∈ ndPair) →
    ∀ (j k : ℕ), 0 < k → baseMap^[j + k] b = baseMap^[j] b →
    let Rb : Fiber → Fiber := (List.range k).foldl
      (fun acc m => fiberMap (baseMap^[j + m] b) ∘ acc) id
    let degR : ℕ := (Finset.range k).prod (fun m => fiberDeg (baseMap^[j + m] b))
    (Set.ncard {w : Fiber | IsPrePer Rb w} ≤ (if degR = 1 then 2 else returnBound degR) ∧
      {w : Fiber | IsPrePer Rb w}.Finite)

end DynSUnits
