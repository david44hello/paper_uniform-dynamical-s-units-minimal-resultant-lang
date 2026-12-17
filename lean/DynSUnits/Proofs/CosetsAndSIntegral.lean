/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DynSUnits.Defs.Core
public import DynSUnits.Defs.Inputs
public import DynSUnits.Proofs.Depth5Preimages
public import DynSUnits.Proofs.AlgebraicCores
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Linear-in-Rank Coset Hits, 1D-Only Relative S-Integrality, and Primitive Prime Divisors

Proofs of:
- `prop_7_2_early_hits`
- `prop_7_3_late_hits`
- `thm_1_1_coset_hits`
- `thm_1_1_s_unit_cor`
- `thm_1_2_part1_s_integral_1D`
- `thm_1_2_part1_normalized`
- `thm_1_2_part2_ppd`
-/

namespace DynSUnits.TrackB

/-! ### Shared Helpers -/

/-- Invoke `Vojta1DHyp.vojta_3mk` at `η = 1` to deduce `H / 2 - C_err ≤ W`. -/
private lemma vojta1D_lower_bound {AlgVal FieldObj : Type*}
    (V : Vojta1DHyp AlgVal FieldObj) {H W C_err : ℝ}
    (hdata : ∃ (z : AlgVal) (E_f : FieldObj) (b : ℕ) (e1 e2 : ℝ),
      1 ≤ b ∧ V.ne01 z ∧ V.degQ z ≤ b ∧ V.inField z E_f ∧
      H - e1 ≤ V.h z ∧
      V.N1 E_f z ≤ W + e2 ∧
      e1 / 2 + e2 + V.dField E_f + (V.C_3mk b 1 : ℝ) ≤ C_err) :
    H / 2 - C_err ≤ W := by
  rcases hdata with ⟨z, E_f, b, e1, e2, hb, hne01, hdeg, hin, hH, hN1, herr⟩
  have hv := V.vojta_3mk b 1 hb (by norm_num) z E_f hne01 hdeg hin
  simp only [Rat.cast_one] at hv
  linarith

/-- For `d ≥ 2`, `(n : ℝ) < (d : ℝ) ^ n`. -/
private lemma nat_lt_pow_real {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : (n : ℝ) < (d : ℝ) ^ n := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ n ≤ d ^ n := Nat.pow_le_pow_left hd n
  exact_mod_cast lt_of_lt_of_le h1 h2

/-- `g_late d C2` satisfies `1 ≤ g_late` and `8 * d^5 * C2 < d^(g_late) - 1`. -/
private lemma g_late_spec {d : ℕ} (hd : 2 ≤ d) {C2 : ℝ} (hC2 : 0 ≤ C2) :
    1 ≤ g_late d C2 ∧ 8 * (d : ℝ) ^ 5 * C2 < (d : ℝ) ^ (g_late d C2) - 1 := by
  unfold g_late
  constructor
  · omega
  · set N := Nat.ceil (8 * (d : ℝ) ^ 5 * C2)
    have hceil : 8 * (d : ℝ) ^ 5 * C2 ≤ (N : ℝ) := Nat.le_ceil _
    have hpow : ((N + 2 : ℕ) : ℝ) < (d : ℝ) ^ (N + 2) := nat_lt_pow_real hd (N + 2)
    push_cast at hpow
    have _ := hC2
    linarith

/-- Sum of a nonnegative function over a `biUnion` is at most the sum of its sums. -/
private lemma sum_biUnion_le_sum_of_nonneg {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {s : Finset ι} {t : ι → Finset α} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    (s.biUnion t).sum f ≤ s.sum fun i => (t i).sum f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have hunion : (t i ∪ s.biUnion t).sum f ≤ (t i).sum f + (s.biUnion t).sum f := by
        have h1 : (t i ∪ s.biUnion t).sum f + (t i ∩ s.biUnion t).sum f =
            (t i).sum f + (s.biUnion t).sum f := Finset.sum_union_inter
        have h2 : 0 ≤ (t i ∩ s.biUnion t).sum f := Finset.sum_nonneg fun a _ => hf a
        linarith
      linarith

/-- For any strictly `g`-spaced sequence `ns`, `((d : ℝ)^g - 1) * ∑_{j < m} d^(ns j) < d^(ns m)`. -/
private lemma geom_spaced_sum_lt {d g : ℕ} (hd : 2 ≤ d) (hg : 1 ≤ g)
    {L : ℕ} (ns : Fin L → ℕ)
    (hstep : ∀ (i j : Fin L), i < j → ns i + g ≤ ns j)
    (m : Fin L) :
    ((d : ℝ) ^ g - 1) *
      ((Finset.univ.filter fun j : Fin L => j < m).sum fun j => (d : ℝ) ^ (ns j)) <
      (d : ℝ) ^ (ns m) := by
  have _ := hg
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  suffices ∀ (k : ℕ) (hk : k < L),
      ((d : ℝ) ^ g - 1) *
        ((Finset.univ.filter fun j : Fin L => j.val < k).sum fun j => (d : ℝ) ^ (ns j)) <
        (d : ℝ) ^ (ns ⟨k, hk⟩) by
    exact this m.val m.isLt
  intro k
  induction k with
  | zero =>
      intro hk
      have hemp : (Finset.univ.filter fun j : Fin L => j.val < 0) = ∅ := by
        ext j; simp
      rw [hemp, Finset.sum_empty, mul_zero]
      exact pow_pos hd_pos _
  | succ k ih =>
      intro hk
      have hk_lt : k < L := Nat.lt_of_succ_lt hk
      have hsplit : (Finset.univ.filter fun j : Fin L => j.val < k + 1) =
          insert ⟨k, hk_lt⟩ (Finset.univ.filter fun j : Fin L => j.val < k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, hk_lt⟩ : Fin L) ∉ Finset.univ.filter (fun j : Fin L => j.val < k) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem, mul_add]
      have hih := ih hk_lt
      have hle_ns : ns ⟨k, hk_lt⟩ + g ≤ ns ⟨k + 1, hk⟩ :=
        hstep ⟨k, hk_lt⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])
      have hpow_le : (d : ℝ) ^ (ns ⟨k, hk_lt⟩ + g) ≤ (d : ℝ) ^ (ns ⟨k + 1, hk⟩) :=
        pow_le_pow_right₀ hd_ge1 hle_ns
      have hmul : (d : ℝ) ^ (ns ⟨k, hk_lt⟩) + ((d : ℝ) ^ g - 1) * (d : ℝ) ^ (ns ⟨k, hk_lt⟩) =
          (d : ℝ) ^ (ns ⟨k, hk_lt⟩ + g) := by
        rw [pow_add]; ring
      linarith

/-- Partition a finite set of naturals by residue classes modulo `g ≥ 1`. -/
private lemma card_le_mod_bound (S : Finset ℕ) {g K : ℕ} (hg : 1 ≤ g)
    (hrem : ∀ r < g, (S.filter fun n => n % g = r).card ≤ K) :
    S.card ≤ g * K := by
  have hsub : S ⊆ (Finset.range g).biUnion fun r => S.filter fun n => n % g = r := by
    intro n hn
    exact Finset.mem_biUnion.mpr
      ⟨n % g, Finset.mem_range.mpr (Nat.mod_lt n (by omega)), Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
  calc S.card
      ≤ ((Finset.range g).biUnion fun r => S.filter fun n => n % g = r).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range g).sum fun r => (S.filter fun n => n % g = r).card :=
        Finset.card_biUnion_le
    _ ≤ (Finset.range g).sum fun _ => K :=
        Finset.sum_le_sum fun r hr => hrem r (Finset.mem_range.mp hr)
    _ = g * K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Middle-range index counting: if `lo < d^n * u < hi` for all `n ∈ S`, then
`S.card ≤ 1 + Nat.ceil (logdPlus d (hi / lo))`. -/
private lemma card_middle_range {d : ℕ} (hd : 2 ≤ d) (S : Finset ℕ)
    {u lo hi : ℝ} (_hu : 0 < u) (hlo : 0 < lo)
    (hmem : ∀ n ∈ S, lo < (d : ℝ) ^ n * u ∧ (d : ℝ) ^ n * u < hi) :
    S.card ≤ 1 + Nat.ceil (logdPlus d (hi / lo)) := by
  by_cases hSne : S.Nonempty
  · let nMin := S.min' hSne
    let nMax := S.max' hSne
    have hmin_mem : nMin ∈ S := Finset.min'_mem S hSne
    have hmax_mem : nMax ∈ S := Finset.max'_mem S hSne
    have hle : nMin ≤ nMax := Finset.min'_le S nMax hmax_mem
    have hsub : S ⊆ Finset.Icc nMin nMax := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S n hn, Finset.le_max' S n hn⟩
    have hcard_le : S.card ≤ nMax - nMin + 1 := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    have hlo_min : lo < (d : ℝ) ^ nMin * u := (hmem nMin hmin_mem).1
    have hhi_max : (d : ℝ) ^ nMax * u < hi := (hmem nMax hmax_mem).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
    have hpow_lt : (d : ℝ) ^ (nMax - nMin) < hi / lo := by
      rw [lt_div_iff₀ hlo]
      have hsplit : (d : ℝ) ^ (nMax - nMin) * ((d : ℝ) ^ nMin * u) = (d : ℝ) ^ nMax * u := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      have h1 : (d : ℝ) ^ (nMax - nMin) * lo < (d : ℝ) ^ (nMax - nMin) * ((d : ℝ) ^ nMin * u) :=
        mul_lt_mul_of_pos_left hlo_min (pow_pos hd_pos _)
      linarith
    have hpow_le_max : (d : ℝ) ^ (nMax - nMin) ≤ max 1 (hi / lo) :=
      le_trans (le_of_lt hpow_lt) (le_max_right _ _)
    have hlog_le : ((nMax - nMin : ℕ) : ℝ) * Real.log (d : ℝ) ≤ Real.log (max 1 (hi / lo)) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hd_pos _) hpow_le_max
    have hdiff_le : ((nMax - nMin : ℕ) : ℝ) ≤ logdPlus d (hi / lo) := by
      unfold logdPlus
      exact (le_div_iff₀ hlogd_pos).mpr hlog_le
    have hdiff_nat : nMax - nMin ≤ Nat.ceil (logdPlus d (hi / lo)) :=
      Nat.le_ceil _ |> le_trans hdiff_le |> Nat.cast_le.mp
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    rw [hSne, Finset.card_empty]
    omega

/-- Upper-bounded range counting: if `(d : ℝ) ^ n < R` for all `n ∈ S`, then
`S.card ≤ 1 + Nat.ceil (logdPlus d R)`. -/
private lemma card_upper_pow_range {d : ℕ} (hd : 2 ≤ d) (S : Finset ℕ)
    {R : ℝ} (hmem : ∀ n ∈ S, (d : ℝ) ^ n < R) :
    S.card ≤ 1 + Nat.ceil (logdPlus d R) := by
  by_cases hSne : S.Nonempty
  · let nMax := S.max' hSne
    have hmax_mem : nMax ∈ S := Finset.max'_mem S hSne
    have hsub : S ⊆ Finset.range (nMax + 1) := by
      intro n hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S n hn))
    have hcard_le : S.card ≤ nMax + 1 := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_range] at this
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
    have hpow_le_max : (d : ℝ) ^ nMax ≤ max 1 R :=
      le_trans (le_of_lt (hmem nMax hmax_mem)) (le_max_right _ _)
    have hlog_le : (nMax : ℝ) * Real.log (d : ℝ) ≤ Real.log (max 1 R) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hd_pos _) hpow_le_max
    have hle_logd : (nMax : ℝ) ≤ logdPlus d R := by
      unfold logdPlus
      exact (le_div_iff₀ hlogd_pos).mpr hlog_le
    have hnat : nMax ≤ Nat.ceil (logdPlus d R) :=
      Nat.le_ceil _ |> le_trans hle_logd |> Nat.cast_le.mp
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    rw [hSne, Finset.card_empty]
    omega

/-- Monotonicity of `logdPlus d` for `d ≥ 2`. -/
private lemma logdPlus_mono {d : ℕ} (hd : 2 ≤ d) {x y : ℝ} (hxy : x ≤ y) :
    logdPlus d x ≤ logdPlus d y := by
  unfold logdPlus
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 x)) (max_le_max_left 1 hxy))
    (le_of_lt hlogd_pos)

/-! ### Part V: Theorem 1.1 (Cosets & S-Units) -/

theorem prop_7_2_early_hits {Pt AlgVal FieldObj RowIdx PlaceIdx : Type*}
    [DecidableEq Pt] [DecidableEq RowIdx] [DecidableEq PlaceIdx]
    (M : CosetOrbitModel Pt AlgVal FieldObj RowIdx PlaceIdx) :
    (M.hitIndices.filter fun n =>
      (M.d : ℝ) ^ n * M.u ≤ delta_early M.t * M.B / (2 * M.A)).card ≤
      max (10000 * M.t ^ 2) (32 * M.t * (M.r + 2)) := by
  let earlySet := M.hitIndices.filter fun n =>
    (M.d : ℝ) ^ n * M.u ≤ delta_early M.t * M.B / (2 * M.A)
  change earlySet.card ≤ _
  by_cases hsmall : earlySet.card ≤ 10000 * M.t ^ 2
  · exact le_trans hsmall (le_max_left _ _)
  · have hge : 10000 * M.t ^ 2 ≤ earlySet.card := Nat.le_of_not_ge hsmall
    rcases M.earlyMatrixData hge with ⟨rows, W, V, hB_pos, hsupp, hWV, hI0, hrank⟩
    rcases thm_probabilistic_row_sparsification rows earlySet W V M.t M.ht M.B hB_pos
        hge hsupp hWV hI0 with ⟨J₂, hJ2_sub, hJ2_card, hJ2_li⟩
    have hJ2_le : J₂.card ≤ M.r + 2 := hrank J₂ hJ2_sub hJ2_li
    have ht_pos : (0 : ℝ) < (M.t : ℝ) := by
      have := M.ht
      exact_mod_cast (by omega : 0 < M.t)
    have hJ2_le_r : (J₂.card : ℝ) ≤ (M.r + 2 : ℕ) := by exact_mod_cast hJ2_le
    have hcard_r : (earlySet.card : ℝ) ≤ (32 * M.t * (M.r + 2) : ℕ) := by
      have hp : p_early M.t = 1 / (4 * (M.t : ℝ)) := rfl
      rw [hp] at hJ2_card
      have h1 : (earlySet.card : ℝ) / (32 * (M.t : ℝ)) ≤ (M.r + 2 : ℕ) := by
        have heq : 1 / (4 * (M.t : ℝ)) * (earlySet.card : ℝ) / 8 =
            (earlySet.card : ℝ) / (32 * (M.t : ℝ)) := by ring
        linarith
      have h2 : (earlySet.card : ℝ) ≤ 32 * (M.t : ℝ) * ((M.r + 2 : ℕ) : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * (M.t : ℝ))).mp h1
        linarith
      push_cast
      push_cast at h2
      linarith
    have hcard_nat : earlySet.card ≤ 32 * M.t * (M.r + 2) := by exact_mod_cast hcard_r
    exact le_trans hcard_nat (le_max_right _ _)

theorem prop_7_3_late_hits {Pt AlgVal FieldObj RowIdx PlaceIdx : Type*}
    [DecidableEq Pt] [DecidableEq RowIdx] [DecidableEq PlaceIdx]
    (M : CosetOrbitModel Pt AlgVal FieldObj RowIdx PlaceIdx) :
    1 ≤ g_late M.d M.C2 ∧
    (M.hitIndices.filter fun n =>
      5 ≤ n ∧ 4 * (M.d : ℝ) ^ 5 * (1 + M.C1) * (M.B + M.u) ≤ (M.d : ℝ) ^ n * M.u).card ≤
      g_late M.d M.C2 * (M.r + 1) := by
  have hg_spec := g_late_spec M.hd (le_trans zero_le_one M.hC2_ge_one)
  refine ⟨hg_spec.1, ?_⟩
  rcases lem_depth5_three_preimages M.f M.hf_surj M.hf_rh M.β M.hβ_nonexc with
    ⟨θ₁, θ₂, θ₃, h12, h13, h23, hθ1, hθ2, hθ3⟩
  let lateSet := M.hitIndices.filter fun n =>
    5 ≤ n ∧ 4 * (M.d : ℝ) ^ 5 * (1 + M.C1) * (M.B + M.u) ≤ (M.d : ℝ) ^ n * M.u
  change lateSet.card ≤ _
  have hd_pos : (0 : ℝ) < (M.d : ℝ) := by
    have := M.hd
    exact_mod_cast (by omega : 0 < M.d)
  have hd5_pos : (0 : ℝ) < (M.d : ℝ) ^ 5 := pow_pos hd_pos 5
  have htrap : ∀ n ∈ lateSet,
      (M.d : ℝ) ^ n * M.u / (4 * (M.d : ℝ) ^ 5) ≤ (M.suppPlaces n).sum M.nu ∧
      (M.suppPlaces n).sum M.nu ≤ 2 * M.C2 * ((M.d : ℝ) ^ n * M.u) := by
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hdata := M.late_vojta_data θ₁ θ₂ θ₃ h12 h13 h23 hθ1 hθ2 hθ3 n hnf.1 hnf.2.1
    have hlb := vojta1D_lower_bound M.vojta1D hdata.1
    have hub := hdata.2
    have hlate_ineq := hnf.2.2
    have hC1_bound : M.C1 * (M.B + M.u) ≤ (M.d : ℝ) ^ n * M.u / (4 * (M.d : ℝ) ^ 5) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M.d : ℝ) ^ 5)]
      have h1 : M.C1 ≤ 1 + M.C1 := by linarith
      have hBu_nn : 0 ≤ M.B + M.u := by linarith [M.hB_nonneg, M.hu_pos]
      have hprod : 4 * (M.d : ℝ) ^ 5 * M.C1 ≤ 4 * (M.d : ℝ) ^ 5 * (1 + M.C1) := by nlinarith
      have hprod2 : (4 * (M.d : ℝ) ^ 5 * M.C1) * (M.B + M.u) ≤
          (4 * (M.d : ℝ) ^ 5 * (1 + M.C1)) * (M.B + M.u) :=
        mul_le_mul_of_nonneg_right hprod hBu_nn
      linarith
    have hB_le : M.B ≤ (M.d : ℝ) ^ n * M.u := by
      have hd_ge1 : (1 : ℝ) ≤ (M.d : ℝ) := by
        have := M.hd
        exact_mod_cast (by omega : 1 ≤ M.d)
      have hd5_ge1 : (1 : ℝ) ≤ (M.d : ℝ) ^ 5 := one_le_pow₀ hd_ge1
      have h1C1 : (2 : ℝ) ≤ 1 + M.C1 := by linarith [M.hC1_ge_one]
      have hcoeff_ge1 : (1 : ℝ) ≤ 4 * (M.d : ℝ) ^ 5 * (1 + M.C1) := by nlinarith
      have hBu_nn : 0 ≤ M.B + M.u := by linarith [M.hB_nonneg, M.hu_pos]
      have : M.B + M.u ≤ 4 * (M.d : ℝ) ^ 5 * (1 + M.C1) * (M.B + M.u) := by nlinarith
      linarith [M.hu_pos]
    constructor
    · have hdiv : (M.d : ℝ) ^ n * M.u / (M.d : ℝ) ^ 5 / 2 =
          (M.d : ℝ) ^ n * M.u / (2 * (M.d : ℝ) ^ 5) := by ring
      have hhalf : (M.d : ℝ) ^ n * M.u / (2 * (M.d : ℝ) ^ 5) =
          (M.d : ℝ) ^ n * M.u / (4 * (M.d : ℝ) ^ 5) +
          (M.d : ℝ) ^ n * M.u / (4 * (M.d : ℝ) ^ 5) := by ring
      linarith
    · have hC2_nn : 0 ≤ M.C2 := le_trans zero_le_one M.hC2_ge_one
      nlinarith
  apply card_le_mod_bound lateSet hg_spec.1
  intro rem _
  let cls := lateSet.filter fun n => n % g_late M.d M.C2 = rem
  let L := cls.card
  let emb : Fin L ↪o ℕ := cls.orderEmbOfFin rfl
  let ns : Fin L → ℕ := fun i => emb i
  have hns_mem : ∀ i, ns i ∈ lateSet := fun i =>
    (Finset.mem_filter.mp (cls.orderEmbOfFin_mem rfl i)).1
  have hns_hit : ∀ i, ns i ∈ M.hitIndices := fun i =>
    (Finset.mem_filter.mp (hns_mem i)).1
  have hns_step : ∀ i j : Fin L, i < j → ns i + g_late M.d M.C2 ≤ ns j := by
    intro i j hij
    have hlt : ns i < ns j := emb.strictMono hij
    have hi_mod : ns i % g_late M.d M.C2 = rem :=
      (Finset.mem_filter.mp (cls.orderEmbOfFin_mem rfl i)).2
    have hj_mod : ns j % g_late M.d M.C2 = rem :=
      (Finset.mem_filter.mp (cls.orderEmbOfFin_mem rfl j)).2
    have hdi := Nat.div_add_mod (ns i) (g_late M.d M.C2)
    have hdj := Nat.div_add_mod (ns j) (g_late M.d M.C2)
    have hq_lt : ns i / g_late M.d M.C2 < ns j / g_late M.d M.C2 := by
      by_contra hge
      have hle_q : ns j / g_late M.d M.C2 ≤ ns i / g_late M.d M.C2 := Nat.le_of_not_gt hge
      have := Nat.mul_le_mul_left (g_late M.d M.C2) hle_q
      omega
    have hq_succ : ns i / g_late M.d M.C2 + 1 ≤ ns j / g_late M.d M.C2 := hq_lt
    have hmul := Nat.mul_le_mul_left (g_late M.d M.C2) hq_succ
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hfresh : ∀ a : Fin L, ∃ v : PlaceIdx,
      v ∈ M.suppPlaces (ns a) ∧ ∀ b : Fin L, b < a → v ∉ M.suppPlaces (ns b) := by
    intro a
    let prevPlaces := (Finset.univ.filter fun b : Fin L => b < a).biUnion fun b => M.suppPlaces (ns b)
    have hprev_lt : prevPlaces.sum M.nu < (M.suppPlaces (ns a)).sum M.nu := by
      have h1 : prevPlaces.sum M.nu ≤
          (Finset.univ.filter fun b : Fin L => b < a).sum fun b => (M.suppPlaces (ns b)).sum M.nu :=
        sum_biUnion_le_sum_of_nonneg M.hnu_nonneg
      have h2 : (Finset.univ.filter fun b : Fin L => b < a).sum (fun b => (M.suppPlaces (ns b)).sum M.nu) ≤
          2 * M.C2 * M.u *
            ((Finset.univ.filter fun b : Fin L => b < a).sum fun b => (M.d : ℝ) ^ (ns b)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        have := (htrap (ns b) (hns_mem b)).2
        linarith
      have hgeom := geom_spaced_sum_lt M.hd hg_spec.1 ns hns_step a
      have hdg_pos : 0 < (M.d : ℝ) ^ (g_late M.d M.C2) - 1 := by
        have hC2_nn : 0 ≤ M.C2 := le_trans zero_le_one M.hC2_ge_one
        have : (0 : ℝ) ≤ 8 * (M.d : ℝ) ^ 5 * M.C2 := by positivity
        linarith [hg_spec.2]
      have hsum_lt : ((Finset.univ.filter fun b : Fin L => b < a).sum fun b => (M.d : ℝ) ^ (ns b)) <
          (M.d : ℝ) ^ (ns a) / ((M.d : ℝ) ^ (g_late M.d M.C2) - 1) :=
        (lt_div_iff₀ hdg_pos).mpr (by linarith)
      have h3 : 2 * M.C2 * M.u *
          ((Finset.univ.filter fun b : Fin L => b < a).sum fun b => (M.d : ℝ) ^ (ns b)) <
          (M.d : ℝ) ^ (ns a) * M.u / (4 * (M.d : ℝ) ^ 5) := by
        have hC2_pos : 0 < M.C2 := lt_of_lt_of_le zero_lt_one M.hC2_ge_one
        have hmul_lt := mul_lt_mul_of_pos_left hsum_lt
          (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hC2_pos) M.hu_pos)
        have hcoeff : 2 * M.C2 / ((M.d : ℝ) ^ (g_late M.d M.C2) - 1) <
            1 / (4 * (M.d : ℝ) ^ 5) := by
          rw [div_lt_div_iff₀ hdg_pos (by positivity)]
          linarith [hg_spec.2]
        have hpow_u_pos : 0 < (M.d : ℝ) ^ (ns a) * M.u := mul_pos (pow_pos hd_pos _) M.hu_pos
        have hmul2 := mul_lt_mul_of_pos_right hcoeff hpow_u_pos
        have hlhs_eq : 2 * M.C2 * M.u * ((M.d : ℝ) ^ (ns a) / ((M.d : ℝ) ^ (g_late M.d M.C2) - 1)) =
            (2 * M.C2 / ((M.d : ℝ) ^ (g_late M.d M.C2) - 1)) * ((M.d : ℝ) ^ (ns a) * M.u) := by ring
        have hrhs_eq : 1 / (4 * (M.d : ℝ) ^ 5) * ((M.d : ℝ) ^ (ns a) * M.u) =
            (M.d : ℝ) ^ (ns a) * M.u / (4 * (M.d : ℝ) ^ 5) := by ring
        linarith
      exact lt_of_le_of_lt (le_trans h1 h2) (lt_of_lt_of_le h3 (htrap (ns a) (hns_mem a)).1)
    by_contra hno
    push Not at hno
    have hsub : M.suppPlaces (ns a) ⊆ prevPlaces := by
      intro v hv
      rcases hno v hv with ⟨b, hba, hvb⟩
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hba⟩, hvb⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => M.hnu_nonneg w)
    linarith
  let vs : Fin L → PlaceIdx := fun a => (hfresh a).choose
  have hvs_mem : ∀ a : Fin L, vs a ∈ M.suppPlaces (ns a) := fun a => (hfresh a).choose_spec.1
  have hvs_not : ∀ a b : Fin L, b < a → vs a ∉ M.suppPlaces (ns b) :=
    fun a b hba => (hfresh a).choose_spec.2 b hba
  have hli : LinearIndependent ℝ (fun b : Fin L => fun a : Fin L => (M.ordQ (vs a) (ns b) : ℝ)) := by
    apply lem_upper_triangular_rank
    · intro a
      have hne : M.ordQ (vs a) (ns a) ≠ 0 := (M.hsupp_mem (ns a) (vs a)).mp (hvs_mem a)
      exact_mod_cast hne
    · intro a b hba
      have hzero : M.ordQ (vs a) (ns b) = 0 := by
        by_contra hne
        exact hvs_not a b hba ((M.hsupp_mem (ns b) (vs a)).mpr hne)
      exact_mod_cast hzero
  exact M.val_rank_bound L ns vs hns_hit hli

theorem thm_1_1_coset_hits {Pt AlgVal FieldObj RowIdx PlaceIdx : Type*}
    [DecidableEq Pt] [DecidableEq RowIdx] [DecidableEq PlaceIdx]
    (M : CosetOrbitModel Pt AlgVal FieldObj RowIdx PlaceIdx) :
    let C_eff := C_eff_coset M.d M.t M.B_preper M.A M.C1 M.C2
    1 ≤ C_eff ∧
    M.hitIndices.card + 1 ≤ C_eff * (1 + M.r) ∧
    M.B_preper ≤ C_eff * (1 + M.r) := by
  dsimp only
  let C_eff := C_eff_coset M.d M.t M.B_preper M.A M.C1 M.C2
  let K_wand := 6 + 10000 * M.t ^ 2 + 64 * M.t + g_late M.d M.C2 + 1 +
    Nat.ceil (logdPlus M.d (16 * M.A * (M.d : ℝ) ^ 5 * (1 + M.C1) / delta_early M.t))
  have hC_ge_K : K_wand ≤ C_eff := le_max_right _ _
  have hC_ge_B : M.B_preper ≤ C_eff := le_max_left _ _
  have hC_ge_1 : 1 ≤ C_eff := le_trans (by omega : 1 ≤ K_wand) hC_ge_K
  refine ⟨hC_ge_1, ?_, ?_⟩
  · -- Partition hitIndices into small (< 5), early, middle, late
    let smallSet := M.hitIndices.filter fun n => n < 5
    let earlySet := M.hitIndices.filter fun n =>
      (M.d : ℝ) ^ n * M.u ≤ delta_early M.t * M.B / (2 * M.A)
    let lateSet := M.hitIndices.filter fun n =>
      5 ≤ n ∧ 4 * (M.d : ℝ) ^ 5 * (1 + M.C1) * (M.B + M.u) ≤ (M.d : ℝ) ^ n * M.u
    let midSet := M.hitIndices.filter fun n =>
      5 ≤ n ∧ delta_early M.t * M.B / (2 * M.A) < (M.d : ℝ) ^ n * M.u ∧
        (M.d : ℝ) ^ n * M.u < 4 * (M.d : ℝ) ^ 5 * (1 + M.C1) * (M.B + M.u)
    have hcover : M.hitIndices ⊆ smallSet ∪ earlySet ∪ midSet ∪ lateSet := by
      intro n hn
      by_cases h5 : n < 5
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h5⟩)))
      · have h5' : 5 ≤ n := Nat.le_of_not_lt h5
        by_cases he : (M.d : ℝ) ^ n * M.u ≤ delta_early M.t * M.B / (2 * M.A)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, he⟩)))
        · by_cases hl : 4 * (M.d : ℝ) ^ 5 * (1 + M.C1) * (M.B + M.u) ≤ (M.d : ℝ) ^ n * M.u
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h5', hl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hn, h5', lt_of_not_ge he, lt_of_not_ge hl⟩))
    have hsmall_card : smallSet.card ≤ 5 := by
      have hsub : smallSet ⊆ Finset.range 5 := fun n hn =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hearly_card : earlySet.card ≤ max (10000 * M.t ^ 2) (32 * M.t * (M.r + 2)) :=
      prop_7_2_early_hits M
    have hlate_card : lateSet.card ≤ g_late M.d M.C2 * (M.r + 1) :=
      (prop_7_3_late_hits M).2
    let R_mid : ℝ := 16 * M.A * (M.d : ℝ) ^ 5 * (1 + M.C1) / delta_early M.t
    have hmid_card : midSet.card ≤ 1 + Nat.ceil (logdPlus M.d R_mid) := by
      have ht_pos : (0 : ℝ) < (M.t : ℝ) := by
        have := M.ht
        exact_mod_cast (by omega : 0 < M.t)
      have hd_pos : (0 : ℝ) < (M.d : ℝ) := by
        have := M.hd
        exact_mod_cast (by omega : 0 < M.d)
      have hd5_pos : (0 : ℝ) < (M.d : ℝ) ^ 5 := pow_pos hd_pos 5
      have h1C1_pos : 0 < 1 + M.C1 := by linarith [M.hC1_ge_one]
      have hdelta_pos : 0 < delta_early M.t := by
        unfold delta_early p_early; positivity
      have hdelta_le1 : delta_early M.t ≤ 1 := by
        unfold delta_early p_early
        have ht1 : (1 : ℝ) ≤ (M.t : ℝ) := by exact_mod_cast M.ht
        have : 1 / (4 * (M.t : ℝ)) / (10000 * (M.t : ℝ)) = 1 / (40000 * (M.t : ℝ) ^ 2) := by ring
        rw [this, div_le_one (by positivity)]
        nlinarith
      by_cases hBu : M.B ≤ M.u
      · have hupper : ∀ n ∈ midSet, (M.d : ℝ) ^ n < R_mid := by
          intro n hn
          have hlt := (Finset.mem_filter.mp hn).2.2.2
          have hfac : 0 < 4 * (M.d : ℝ) ^ 5 * (1 + M.C1) := by positivity
          have h1 : (M.d : ℝ) ^ n * M.u < 8 * (M.d : ℝ) ^ 5 * (1 + M.C1) * M.u := by nlinarith
          have h2 : (M.d : ℝ) ^ n < 8 * (M.d : ℝ) ^ 5 * (1 + M.C1) :=
            lt_of_mul_lt_mul_right h1 (le_of_lt M.hu_pos)
          have h3 : 8 * (M.d : ℝ) ^ 5 * (1 + M.C1) ≤ R_mid := by
            dsimp only [R_mid]
            rw [le_div_iff₀ hdelta_pos]
            have h8pos : 0 < 8 * (M.d : ℝ) ^ 5 * (1 + M.C1) := by positivity
            have hA2 : 1 ≤ 2 * M.A := by linarith [M.hA_ge_two]
            have hmul1 : 8 * (M.d : ℝ) ^ 5 * (1 + M.C1) * delta_early M.t ≤
                8 * (M.d : ℝ) ^ 5 * (1 + M.C1) * (2 * M.A) :=
              mul_le_mul_of_nonneg_left (le_trans hdelta_le1 hA2) (le_of_lt h8pos)
            linarith
          linarith
        exact card_upper_pow_range M.hd midSet hupper
      · push Not at hBu
        have hB_pos : 0 < M.B := lt_trans M.hu_pos hBu
        have hlo_pos : 0 < delta_early M.t * M.B / (2 * M.A) := by
          have hA_pos : 0 < M.A := by linarith [M.hA_ge_two]
          positivity
        have hmem_mid : ∀ n ∈ midSet,
            delta_early M.t * M.B / (2 * M.A) < (M.d : ℝ) ^ n * M.u ∧
            (M.d : ℝ) ^ n * M.u < 8 * (M.d : ℝ) ^ 5 * (1 + M.C1) * M.B := by
          intro n hn
          have hf := (Finset.mem_filter.mp hn).2.2
          refine ⟨hf.1, ?_⟩
          have hfac : 0 < 4 * (M.d : ℝ) ^ 5 * (1 + M.C1) := by positivity
          nlinarith [hf.2]
        have hcard := card_middle_range M.hd midSet M.hu_pos hlo_pos hmem_mid
        have hratio : 8 * (M.d : ℝ) ^ 5 * (1 + M.C1) * M.B / (delta_early M.t * M.B / (2 * M.A)) =
            R_mid := by
          dsimp only [R_mid]
          have hA_ne : M.A ≠ 0 := by linarith [M.hA_ge_two]
          field_simp [ne_of_gt hB_pos, ne_of_gt hdelta_pos, hA_ne]
          ring
        rwa [hratio] at hcard
    have htotal : M.hitIndices.card ≤ smallSet.card + earlySet.card + midSet.card + lateSet.card := by
      calc M.hitIndices.card
          ≤ (smallSet ∪ earlySet ∪ midSet ∪ lateSet).card := Finset.card_le_card hcover
        _ ≤ (smallSet ∪ earlySet ∪ midSet).card + lateSet.card := Finset.card_union_le _ _
        _ ≤ (smallSet ∪ earlySet).card + midSet.card + lateSet.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ smallSet.card + earlySet.card + midSet.card + lateSet.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    have hearly_lin : earlySet.card ≤ (10000 * M.t ^ 2 + 64 * M.t) * (1 + M.r) := by
      rcases le_total (10000 * M.t ^ 2) (32 * M.t * (M.r + 2)) with h | h
      · rw [max_eq_right h] at hearly_card
        have h32 : 32 * M.t * (M.r + 2) ≤ 64 * M.t * (1 + M.r) := by nlinarith
        have h64 : 64 * M.t * (1 + M.r) ≤ (10000 * M.t ^ 2 + 64 * M.t) * (1 + M.r) := by nlinarith
        omega
      · rw [max_eq_left h] at hearly_card
        have h1 : 10000 * M.t ^ 2 ≤ (10000 * M.t ^ 2 + 64 * M.t) * (1 + M.r) := by nlinarith
        omega
    have hstep_sum : M.hitIndices.card + 1 ≤ K_wand * (1 + M.r) := by
      have h1r : 1 ≤ 1 + M.r := by omega
      have h6 : 6 ≤ 6 * (1 + M.r) := Nat.le_mul_of_pos_right 6 (by omega)
      have hmid_mul : 1 + Nat.ceil (logdPlus M.d R_mid) ≤
          (1 + Nat.ceil (logdPlus M.d R_mid)) * (1 + M.r) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hlate_mul : g_late M.d M.C2 * (M.r + 1) = g_late M.d M.C2 * (1 + M.r) := by ring
      have hK_expand : K_wand * (1 + M.r) =
          6 * (1 + M.r) + (10000 * M.t ^ 2 + 64 * M.t) * (1 + M.r) +
          g_late M.d M.C2 * (1 + M.r) + (1 + Nat.ceil (logdPlus M.d R_mid)) * (1 + M.r) := by
        dsimp only [K_wand, R_mid]; ring
      omega
    exact le_trans hstep_sum (Nat.mul_le_mul_right (1 + M.r) hC_ge_K)
  · exact le_trans hC_ge_B (Nat.le_mul_of_pos_right C_eff (by omega))

theorem thm_1_1_s_unit_cor (C_eff : ℕ → ℕ → ℕ → ℕ) (d t D s hits : ℕ)
    (hs : 1 ≤ s) (hbound : hits ≤ C_eff d t D * (1 + (s - 1))) :
    hits ≤ C_eff d t D * s ∧
    (t = 1 → D = 2 * s → hits ≤ (C_eff d 1 (2 * s) * s)) := by
  have hs_eq : 1 + (s - 1) = s := by omega
  rw [hs_eq] at hbound
  refine ⟨hbound, ?_⟩
  rintro rfl rfl
  exact hbound

/-! ### Part VI: Theorem 1.2 (1D-Only Relative S-Integrality & PPD) -/

theorem thm_1_2_part1_s_integral_1D {Pt AlgVal FieldObj PlaceE : Type*}
    [DecidableEq Pt] [DecidableEq PlaceE]
    (M : SIntegral1DModel Pt AlgVal FieldObj PlaceE) :
    1 ≤ C_int_formula M.d M.D M.C6 ∧
    (M.sIntIndices.card : ℝ) ≤
      logdPlus M.d ((1 + M.h_coeff) / M.u) + (C_int_formula M.d M.D M.C6 : ℝ) * (M.S_card : ℝ) := by
  have hCint_ge1 : 1 ≤ C_int_formula M.d M.D M.C6 := by
    unfold C_int_formula; omega
  refine ⟨hCint_ge1, ?_⟩
  let n0 : ℕ := Nat.ceil (logdPlus M.d ((1 + M.h_coeff) / M.u))
  let u' : ℝ := (M.d : ℝ) ^ n0 * M.u
  let A : ℝ := (C_param M.d : ℝ) + 2
  let C7 : ℝ := (C_param M.d : ℝ) + 3
  let C8 : ℝ := 4 * (M.d : ℝ) ^ 5 * (1 + M.C6)
  have hd_pos : (0 : ℝ) < (M.d : ℝ) := by
    have := M.hd
    exact_mod_cast (by omega : 0 < M.d)
  have hd5_pos : (0 : ℝ) < (M.d : ℝ) ^ 5 := pow_pos hd_pos 5
  have hu'_pos : 0 < u' := mul_pos (pow_pos hd_pos n0) M.hu_pos
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hC7_ge1 : 1 ≤ C7 := by dsimp only [C7]; linarith [Nat.cast_nonneg (α := ℝ) (C_param M.d)]
  have hC8_pos : 0 < C8 := by
    dsimp only [C8]
    have : 0 < 1 + M.C6 := by linarith [M.hC6_nonneg]
    positivity
  -- Partition sIntIndices into 5 parts
  let initSet := M.sIntIndices.filter fun n => n < n0
  let pre5Set := M.sIntIndices.filter fun n => n0 ≤ n ∧ n < n0 + 5
  let earlySet := M.sIntIndices.filter fun n =>
    n0 ≤ n ∧ (M.d : ℝ) ^ (n - n0) * u' ≤ M.B / (8 * A)
  let lateSet := M.sIntIndices.filter fun n =>
    n0 + 5 ≤ n ∧ C8 * (M.B + u') ≤ (M.d : ℝ) ^ (n - n0) * u'
  let midSet := M.sIntIndices.filter fun n =>
    n0 + 5 ≤ n ∧ M.B / (8 * A) < (M.d : ℝ) ^ (n - n0) * u' ∧
      (M.d : ℝ) ^ (n - n0) * u' < C8 * (M.B + u')
  have hcover : M.sIntIndices ⊆ initSet ∪ pre5Set ∪ earlySet ∪ midSet ∪ lateSet := by
    intro n hn
    by_cases hlt0 : n < n0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hlt0⟩))))
    · have hge0 : n0 ≤ n := Nat.le_of_not_lt hlt0
      by_cases hlt5 : n < n0 + 5
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hge0, hlt5⟩))))
      · have hge5 : n0 + 5 ≤ n := Nat.le_of_not_lt hlt5
        by_cases he : (M.d : ℝ) ^ (n - n0) * u' ≤ M.B / (8 * A)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hge0, he⟩)))
        · by_cases hl : C8 * (M.B + u') ≤ (M.d : ℝ) ^ (n - n0) * u'
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hge5, hl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hn, hge5, lt_of_not_ge he, lt_of_not_ge hl⟩))
  -- 1. initSet.card ≤ n0
  have hinit_card : initSet.card ≤ n0 := by
    have hsub : initSet ⊆ Finset.range n0 := fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    exact le_trans (Finset.card_le_card hsub) (by simp)
  -- 2. pre5Set.card ≤ 5
  have hpre5_card : pre5Set.card ≤ 5 := by
    have hsub : pre5Set ⊆ Finset.Ico n0 (n0 + 5) := fun n hn =>
      Finset.mem_Ico.mpr (Finset.mem_filter.mp hn).2
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  -- 3. earlySet.card ≤ 3 * S_card (from early_prox_ineq)
  have hearly_card : earlySet.card ≤ 3 * M.S_card := by
    by_cases hk0 : earlySet.card = 0
    · omega
    · have hk_pos : 0 < earlySet.card := Nat.pos_of_ne_zero hk0
      have hprox := M.early_prox_ineq hk_pos
      have hB_pos : 0 < M.B := hprox.1
      have hineq : (earlySet.card : ℝ) * M.B ≤ (earlySet.card : ℝ) * M.B / 4 + 2 * M.B * (M.S_card : ℝ) :=
        hprox.2
      have hdiv : (earlySet.card : ℝ) ≤ (3 * M.S_card : ℕ) := by
        push_cast
        nlinarith
      exact_mod_cast hdiv
  -- 4. midSet.card ≤ 1 + Nat.ceil (logdPlus d (16 * A * C8))
  have hmid_card : midSet.card ≤ 1 + Nat.ceil (logdPlus M.d (16 * A * C8)) := by
    let shiftMid := midSet.image (fun n => n - n0)
    have hcard_eq : shiftMid.card = midSet.card := by
      refine Finset.card_image_of_injOn ?_
      intro a ha b hb hab
      have ha0 : n0 ≤ a := by have := (Finset.mem_filter.mp ha).2.1; omega
      have hb0 : n0 ≤ b := by have := (Finset.mem_filter.mp hb).2.1; omega
      change a - n0 = b - n0 at hab
      omega
    rw [← hcard_eq]
    by_cases hBu : M.B ≤ u'
    · apply card_upper_pow_range M.hd shiftMid
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      have hlt := (Finset.mem_filter.mp hn).2.2.2
      have h1 : (M.d : ℝ) ^ (n - n0) * u' < 2 * C8 * u' := by nlinarith
      have h2 : (M.d : ℝ) ^ (n - n0) < 2 * C8 := lt_of_mul_lt_mul_right h1 (le_of_lt hu'_pos)
      have hA_ge2 : (2 : ℝ) ≤ A := by dsimp only [A]; linarith [Nat.cast_nonneg (α := ℝ) (C_param M.d)]
      nlinarith
    · push Not at hBu
      have hB_pos : 0 < M.B := lt_trans hu'_pos hBu
      have hlo_pos : 0 < M.B / (8 * A) := by positivity
      have hmem_s : ∀ m ∈ shiftMid,
          M.B / (8 * A) < (M.d : ℝ) ^ m * u' ∧ (M.d : ℝ) ^ m * u' < 2 * C8 * M.B := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        have hf := (Finset.mem_filter.mp hn).2.2
        exact ⟨hf.1, by nlinarith [hf.2]⟩
      have hc := card_middle_range M.hd shiftMid hu'_pos hlo_pos hmem_s
      have hratio : 2 * C8 * M.B / (M.B / (8 * A)) = 16 * A * C8 := by
        field_simp [ne_of_gt hB_pos, ne_of_gt hA_pos]
        ring
      rwa [hratio] at hc
  -- 5. lateSet.card ≤ g_late d C7 * (D * d^15 * S_card)
  have hg_spec := g_late_spec M.hd (le_trans zero_le_one hC7_ge1)
  have hlate_card : lateSet.card ≤ g_late M.d C7 * (M.D * M.d ^ 15 * M.S_card) := by
    rcases lem_depth5_three_preimages M.f M.hf_surj M.hf_rh M.β M.hβ_nonexc with
      ⟨θ₁, θ₂, θ₃, h12, h13, h23, hθ1, hθ2, hθ3⟩
    let shiftLate := lateSet.image (fun n => n - n0)
    have hcard_eq : shiftLate.card = lateSet.card := by
      refine Finset.card_image_of_injOn ?_
      intro a ha b hb hab
      have ha0 : n0 ≤ a := by have := (Finset.mem_filter.mp ha).2.1; omega
      have hb0 : n0 ≤ b := by have := (Finset.mem_filter.mp hb).2.1; omega
      change a - n0 = b - n0 at hab
      omega
    rw [← hcard_eq]
    have htrap : ∀ m ∈ shiftLate,
        (M.d : ℝ) ^ m * u' / (4 * (M.d : ℝ) ^ 5) ≤ (M.contactPlaces (m + n0)).sum M.nu ∧
        (M.contactPlaces (m + n0)).sum M.nu ≤ 2 * C7 * ((M.d : ℝ) ^ m * u') ∧
        m + n0 ∈ M.sIntIndices := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      have hnf := Finset.mem_filter.mp hn
      have hge0 : n0 ≤ n := by omega
      have hadd : n - n0 + n0 = n := Nat.sub_add_cancel hge0
      rw [hadd]
      have hdata := M.late_vojta_data θ₁ θ₂ θ₃ h12 h13 h23 hθ1 hθ2 hθ3 n hnf.1 hnf.2.1
      have hlb := vojta1D_lower_bound M.vojta1D hdata.1
      have hub := hdata.2
      have hlate_ineq := hnf.2.2
      have hC6_bound : M.C6 * (M.B + u') ≤ (M.d : ℝ) ^ (n - n0) * u' / (4 * (M.d : ℝ) ^ 5) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M.d : ℝ) ^ 5)]
        have hBu_nn : 0 ≤ M.B + u' := by linarith [M.hB_nonneg]
        dsimp only [C8] at hlate_ineq
        have h1 : 4 * (M.d : ℝ) ^ 5 * M.C6 ≤ 4 * (M.d : ℝ) ^ 5 * (1 + M.C6) := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 hBu_nn
        linarith
      have hB_le : M.B ≤ (M.d : ℝ) ^ (n - n0) * u' := by
        have hd_ge1 : (1 : ℝ) ≤ (M.d : ℝ) := by
          have := M.hd
          exact_mod_cast (by omega : 1 ≤ M.d)
        have hd5_ge1 : (1 : ℝ) ≤ (M.d : ℝ) ^ 5 := one_le_pow₀ hd_ge1
        have h1C6 : (1 : ℝ) ≤ 1 + M.C6 := by linarith [M.hC6_nonneg]
        have hC8_ge1 : (1 : ℝ) ≤ C8 := by dsimp only [C8]; nlinarith
        have hBu_nn : 0 ≤ M.B + u' := by linarith [M.hB_nonneg]
        have : M.B + u' ≤ C8 * (M.B + u') := by nlinarith
        linarith
      refine ⟨?_, ?_, hnf.1⟩
      · have hdiv : (M.d : ℝ) ^ (n - n0) * u' / (M.d : ℝ) ^ 5 / 2 =
            (M.d : ℝ) ^ (n - n0) * u' / (2 * (M.d : ℝ) ^ 5) := by ring
        have hhalf : (M.d : ℝ) ^ (n - n0) * u' / (2 * (M.d : ℝ) ^ 5) =
            (M.d : ℝ) ^ (n - n0) * u' / (4 * (M.d : ℝ) ^ 5) +
            (M.d : ℝ) ^ (n - n0) * u' / (4 * (M.d : ℝ) ^ 5) := by ring
        linarith
      · have hC7_nn : 0 ≤ C7 := le_trans zero_le_one hC7_ge1
        nlinarith
    apply card_le_mod_bound shiftLate hg_spec.1
    intro rem _
    let cls := shiftLate.filter fun m => m % g_late M.d C7 = rem
    let L := cls.card
    let emb : Fin L ↪o ℕ := cls.orderEmbOfFin rfl
    let ms : Fin L → ℕ := fun i => emb i
    have hms_mem : ∀ i, ms i ∈ shiftLate := fun i =>
      (Finset.mem_filter.mp (cls.orderEmbOfFin_mem rfl i)).1
    have hms_step : ∀ i j : Fin L, i < j → ms i + g_late M.d C7 ≤ ms j := by
      intro i j hij
      have hlt : ms i < ms j := emb.strictMono hij
      have hi_mod : ms i % g_late M.d C7 = rem :=
        (Finset.mem_filter.mp (cls.orderEmbOfFin_mem rfl i)).2
      have hj_mod : ms j % g_late M.d C7 = rem :=
        (Finset.mem_filter.mp (cls.orderEmbOfFin_mem rfl j)).2
      have hdi := Nat.div_add_mod (ms i) (g_late M.d C7)
      have hdj := Nat.div_add_mod (ms j) (g_late M.d C7)
      have hq_lt : ms i / g_late M.d C7 < ms j / g_late M.d C7 := by
        by_contra hge
        have := Nat.mul_le_mul_left (g_late M.d C7) (Nat.le_of_not_gt hge)
        omega
      have hmul := Nat.mul_le_mul_left (g_late M.d C7) (show ms i / g_late M.d C7 + 1 ≤ ms j / g_late M.d C7 from hq_lt)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    have hfresh : ∀ a : Fin L, ∃ w : PlaceE,
        w ∈ M.contactPlaces (ms a + n0) ∧ ∀ b : Fin L, b < a → w ∉ M.contactPlaces (ms b + n0) := by
      intro a
      let prevPlaces := (Finset.univ.filter fun b : Fin L => b < a).biUnion
        fun b => M.contactPlaces (ms b + n0)
      have hprev_lt : prevPlaces.sum M.nu < (M.contactPlaces (ms a + n0)).sum M.nu := by
        have h1 : prevPlaces.sum M.nu ≤
            (Finset.univ.filter fun b : Fin L => b < a).sum
              fun b => (M.contactPlaces (ms b + n0)).sum M.nu :=
          sum_biUnion_le_sum_of_nonneg M.hnu_nonneg
        have h2 : (Finset.univ.filter fun b : Fin L => b < a).sum
              (fun b => (M.contactPlaces (ms b + n0)).sum M.nu) ≤
            2 * C7 * u' *
              ((Finset.univ.filter fun b : Fin L => b < a).sum fun b => (M.d : ℝ) ^ (ms b)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => ?_
          have := (htrap (ms b) (hms_mem b)).2.1
          linarith
        have hgeom := geom_spaced_sum_lt M.hd hg_spec.1 ms hms_step a
        have hdg_pos : 0 < (M.d : ℝ) ^ (g_late M.d C7) - 1 := by
          have : (0 : ℝ) ≤ 8 * (M.d : ℝ) ^ 5 * C7 := by positivity
          linarith [hg_spec.2]
        have hsum_lt : ((Finset.univ.filter fun b : Fin L => b < a).sum fun b => (M.d : ℝ) ^ (ms b)) <
            (M.d : ℝ) ^ (ms a) / ((M.d : ℝ) ^ (g_late M.d C7) - 1) :=
          (lt_div_iff₀ hdg_pos).mpr (by linarith)
        have h3 : 2 * C7 * u' *
            ((Finset.univ.filter fun b : Fin L => b < a).sum fun b => (M.d : ℝ) ^ (ms b)) <
            (M.d : ℝ) ^ (ms a) * u' / (4 * (M.d : ℝ) ^ 5) := by
          have hC7_pos : 0 < C7 := lt_of_lt_of_le zero_lt_one hC7_ge1
          have hmul_lt := mul_lt_mul_of_pos_left hsum_lt (by positivity : 0 < 2 * C7 * u')
          have hcoeff : 2 * C7 / ((M.d : ℝ) ^ (g_late M.d C7) - 1) <
              1 / (4 * (M.d : ℝ) ^ 5) := by
            rw [div_lt_div_iff₀ hdg_pos (by positivity)]
            linarith [hg_spec.2]
          have hpow_u_pos : 0 < (M.d : ℝ) ^ (ms a) * u' := mul_pos (pow_pos hd_pos _) hu'_pos
          have hmul2 := mul_lt_mul_of_pos_right hcoeff hpow_u_pos
          have hlhs_eq : 2 * C7 * u' * ((M.d : ℝ) ^ (ms a) / ((M.d : ℝ) ^ (g_late M.d C7) - 1)) =
              (2 * C7 / ((M.d : ℝ) ^ (g_late M.d C7) - 1)) * ((M.d : ℝ) ^ (ms a) * u') := by ring
          have hrhs_eq : 1 / (4 * (M.d : ℝ) ^ 5) * ((M.d : ℝ) ^ (ms a) * u') =
              (M.d : ℝ) ^ (ms a) * u' / (4 * (M.d : ℝ) ^ 5) := by ring
          linarith
        exact lt_of_le_of_lt (le_trans h1 h2) (lt_of_lt_of_le h3 (htrap (ms a) (hms_mem a)).1)
      by_contra hno
      push Not at hno
      have hsub : M.contactPlaces (ms a + n0) ⊆ prevPlaces := by
        intro w hw
        rcases hno w hw with ⟨b, hba, hwb⟩
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hba⟩, hwb⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => M.hnu_nonneg w)
      linarith
    let ws : Fin L → PlaceE := fun a => (hfresh a).choose
    have hws_inj : Function.Injective ws := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ha : ws a ∈ M.contactPlaces (ms a + n0) := (hfresh a).choose_spec.1
        rw [hab] at ha
        exact (hfresh b).choose_spec.2 a hlt ha
      · have hb : ws b ∈ M.contactPlaces (ms b + n0) := (hfresh b).choose_spec.1
        rw [← hab] at hb
        exact (hfresh a).choose_spec.2 b hgt hb
    have hws_sub : Finset.univ.image ws ⊆ M.S_places_E := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
      exact M.hcontact_sub_S (ms a + n0) (htrap (ms a) (hms_mem a)).2.2 (hfresh a).choose_spec.1
    have hL_le : L ≤ M.S_places_E.card := by
      have h1 := Finset.card_le_card hws_sub
      rw [Finset.card_image_of_injective _ hws_inj, Finset.card_fin] at h1
      exact h1
    calc L ≤ M.S_places_E.card := hL_le
      _ ≤ M.D5 * M.S_card := M.hS_places_card
      _ = M.D * M.d ^ 15 * M.S_card := by rw [M.hD5_eq]
  -- Combine all 5 ranges
  have htotal : M.sIntIndices.card ≤
      initSet.card + pre5Set.card + earlySet.card + midSet.card + lateSet.card := by
    calc M.sIntIndices.card
        ≤ (initSet ∪ pre5Set ∪ earlySet ∪ midSet ∪ lateSet).card := Finset.card_le_card hcover
      _ ≤ (initSet ∪ pre5Set ∪ earlySet ∪ midSet).card + lateSet.card := Finset.card_union_le _ _
      _ ≤ (initSet ∪ pre5Set ∪ earlySet).card + midSet.card + lateSet.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (initSet ∪ pre5Set).card + earlySet.card + midSet.card + lateSet.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ initSet.card + pre5Set.card + earlySet.card + midSet.card + lateSet.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
  have hlog_nn : 0 ≤ logdPlus M.d ((1 + M.h_coeff) / M.u) := by
    unfold logdPlus
    have hlogd_pos : 0 < Real.log (M.d : ℝ) := by
      have := M.hd
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < M.d))
    exact div_nonneg (Real.log_nonneg (le_max_left 1 _)) (le_of_lt hlogd_pos)
  have hn0_ub : (n0 : ℝ) ≤ logdPlus M.d ((1 + M.h_coeff) / M.u) + 1 := by
    have := Nat.ceil_lt_add_one hlog_nn
    linarith
  have hS_ge1 : (1 : ℝ) ≤ (M.S_card : ℝ) := by exact_mod_cast M.hS_pos
  have hnat_comb : M.sIntIndices.card ≤
      n0 + 5 + 3 * M.S_card + (1 + Nat.ceil (logdPlus M.d (16 * A * C8))) +
      g_late M.d C7 * (M.D * M.d ^ 15 * M.S_card) := by
    omega
  have hr_comb : (M.sIntIndices.card : ℝ) ≤
      (n0 : ℝ) + 5 + 3 * (M.S_card : ℝ) + (1 + (Nat.ceil (logdPlus M.d (16 * A * C8)) : ℝ)) +
      (g_late M.d C7 : ℝ) * ((M.D * M.d ^ 15 : ℕ) : ℝ) * (M.S_card : ℝ) := by
    have hcast : (M.sIntIndices.card : ℝ) ≤
        ((n0 + 5 + 3 * M.S_card + (1 + Nat.ceil (logdPlus M.d (16 * A * C8))) +
          g_late M.d C7 * (M.D * M.d ^ 15 * M.S_card) : ℕ) : ℝ) := by
      exact_mod_cast hnat_comb
    push_cast at hcast ⊢
    linarith
  have hCint_eq : (C_int_formula M.d M.D M.C6 : ℝ) =
      7 + (Nat.ceil (logdPlus M.d (16 * A * C8)) : ℝ) + 3 +
      (g_late M.d C7 : ℝ) * ((M.D * M.d ^ 15 : ℕ) : ℝ) := by
    unfold C_int_formula
    push_cast
    dsimp only [A, C7, C8]
  rw [hCint_eq]
  have hconst_nn : 0 ≤ 7 + (Nat.ceil (logdPlus M.d (16 * A * C8)) : ℝ) := by positivity
  nlinarith

theorem thm_1_2_part1_normalized (d S_card hits C_int : ℕ) (hd : 2 ≤ d) (hS : 1 ≤ S_card)
    (h_coeff M_scale u C0 κ : ℝ)
    (hM : 1 ≤ M_scale) (hC0 : 0 ≤ C0) (hκ : 0 < κ) (hu : κ * M_scale < u)
    (hnorm : h_coeff ≤ C0 * M_scale)
    (h1D : (hits : ℝ) ≤ logdPlus d ((1 + h_coeff) / u) + (C_int : ℝ) * (S_card : ℝ)) :
    (hits : ℝ) ≤ (Nat.ceil (logdPlus d ((1 + C0) / κ)) + C_int : ℝ) * (S_card : ℝ) := by
  have hM_pos : 0 < M_scale := lt_of_lt_of_le zero_lt_one hM
  have hu_pos : 0 < u := lt_trans (mul_pos hκ hM_pos) hu
  have hfrac_le : (1 + h_coeff) / u ≤ (1 + C0) / κ := by
    rw [div_le_div_iff₀ hu_pos hκ]
    have h1 : 1 + h_coeff ≤ (1 + C0) * M_scale := by nlinarith
    have h2 : (1 + h_coeff) * κ ≤ (1 + C0) * (κ * M_scale) := by nlinarith
    have h3 : (1 + C0) * (κ * M_scale) ≤ (1 + C0) * u := by nlinarith
    linarith
  have hlog_le : logdPlus d ((1 + h_coeff) / u) ≤ (Nat.ceil (logdPlus d ((1 + C0) / κ)) : ℝ) :=
    le_trans (logdPlus_mono hd hfrac_le) (Nat.le_ceil _)
  have hS_ge1 : (1 : ℝ) ≤ (S_card : ℝ) := by exact_mod_cast hS
  have hceil_nn : (0 : ℝ) ≤ (Nat.ceil (logdPlus d ((1 + C0) / κ)) : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma congE_iter {Pt AlgVal FieldObj PlaceE PlaceK : Type*}
    [DecidableEq Pt] [DecidableEq PlaceE] [DecidableEq PlaceK]
    (M : PPDModel Pt AlgVal FieldObj PlaceE PlaceK)
    {w : PlaceE} (hgood : M.isGoodE w) {a b : Pt} (h : M.congE w a b) :
    ∀ m : ℕ, M.congE w (M.f^[m] a) (M.f^[m] b) := by
  intro m
  induction m with
  | zero => simpa using h
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact M.congE_map w hgood _ _ ih

private lemma iterate_in_periodicCycle {α : Type*} {f : α → α} {β : α} {p : ℕ}
    (hp : HasExactPeriod f β p) : ∀ t : ℕ, f^[t] β ∈ periodicCycle f β p := by
  intro t
  have hmod : f^[t] β = f^[t % p] β := by
    have hdiv := Nat.div_add_mod t p
    have hmul : ∀ q : ℕ, f^[p * q] β = β := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
          rw [Nat.mul_succ, Function.iterate_add_apply, hp.2.1, ih]
    calc f^[t] β = f^[t % p + p * (t / p)] β := by rw [add_comm, hdiv]
      _ = f^[t % p] (f^[p * (t / p)] β) := Function.iterate_add_apply f (t % p) (p * (t / p)) β
      _ = f^[t % p] β := by rw [hmul (t / p)]
  exact ⟨t % p, Nat.mod_lt t hp.1, hmod.symm⟩

theorem thm_1_2_part2_ppd {Pt AlgVal FieldObj PlaceE PlaceK : Type*}
    [DecidableEq Pt] [DecidableEq PlaceE] [DecidableEq PlaceK]
    (M : PPDModel Pt AlgVal FieldObj PlaceE PlaceK) :
    ∀ n ≥ N_eff_ppd M.d M.C11 M.C10 M.C14, M.f^[n] M.x ≠ M.β →
      ∃ v : PlaceK, M.isGoodK v ∧ M.congK v (M.f^[n] M.x) M.β ∧
        ∀ j < n, M.f^[j] M.x ≠ M.β → ¬ M.congK v (M.f^[j] M.x) M.β := by
  intro n hn hne_n
  have hd_pos : (0 : ℝ) < (M.d : ℝ) := by
    have := M.hd
    exact_mod_cast (by omega : 0 < M.d)
  have hd_sub_pos : (0 : ℝ) < (M.d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M.d : ℝ) := by exact_mod_cast M.hd
    linarith
  have hd5_pos : (0 : ℝ) < (M.d : ℝ) ^ 5 := pow_pos hd_pos 5
  have hd8_pos : (0 : ℝ) < (M.d : ℝ) ^ 8 := pow_pos hd_pos 8
  by_cases hper : ∃ p, HasExactPeriod M.f M.β p
  · -- Case 2: β is periodic of exact period p ≥ 1
    rcases hper with ⟨p, hp⟩
    rcases lem_depth5_periodic_off_cycle M.f M.hf_surj M.hf_rh M.β M.hβ_nonexc hp with
      ⟨r, a, θ₁, θ₂, θ₃, hr1, hr3, hrp, hfra, ha_nc, ha_avoid,
        h12, h13, h23, hθ1, hθ2, hθ3, hθ1_nc, hθ2_nc, hθ3_nc, hθ_avoid⟩
    have hN2_le : max 8 (Nat.ceil (2 * (M.d : ℝ) ^ 8 * M.C14) + 1) ≤ n :=
      le_trans (le_max_right _ _) hn
    have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hN2_le
    have hnr5 : r + 5 ≤ n := by omega
    rcases M.case2_data p hp r a θ₁ θ₂ θ₃ hr1 hr3 hrp hfra ha_nc ha_avoid
        h12 h13 h23 hθ1 hθ2 hθ3 hθ1_nc hθ2_nc hθ3_nc hθ_avoid n hnr5 hne_n with
      ⟨P2, hP2_spec, hP2_vojta⟩
    have hlb := vojta1D_lower_bound M.vojta1D hP2_vojta
    have hdn_gt : 2 * (M.d : ℝ) ^ 8 * M.C14 < (M.d : ℝ) ^ n := by
      have hceil_le : Nat.ceil (2 * (M.d : ℝ) ^ 8 * M.C14) + 1 ≤ n :=
        le_trans (le_max_right _ _) hN2_le
      have h1 : 2 * (M.d : ℝ) ^ 8 * M.C14 ≤ (Nat.ceil (2 * (M.d : ℝ) ^ 8 * M.C14) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (2 * (M.d : ℝ) ^ 8 * M.C14) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil_le
      have h3 : (n : ℝ) < (M.d : ℝ) ^ n := nat_lt_pow_real M.hd n
      linarith
    have hP2_sum_pos : 0 < P2.sum M.nu := by
      have hdiv : M.C14 < (M.d : ℝ) ^ n / (2 * (M.d : ℝ) ^ 8) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have hterm_pos : 0 < (M.d : ℝ) ^ n * M.u / (M.d : ℝ) ^ 8 / 2 - M.C14 * M.u := by
        have heq : (M.d : ℝ) ^ n * M.u / (M.d : ℝ) ^ 8 / 2 - M.C14 * M.u =
            ((M.d : ℝ) ^ n / (2 * (M.d : ℝ) ^ 8) - M.C14) * M.u := by ring
        rw [heq]
        exact mul_pos (by linarith) M.hu_pos
      linarith
    have hP2_ne : P2.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hP2_sum_pos
      linarith
    rcases hP2_ne with ⟨w, hwP2⟩
    rcases hP2_spec w hwP2 with ⟨hw_good, θ, hθ_eq, hcong_nk, hsep_cyc, hsep_mid⟩
    have hθ_iter5 : M.f^[5] θ = a := by
      rcases hθ_eq with rfl | rfl | rfl <;> assumption
    have hθ_iterk : M.f^[r + 5] θ = M.β := by
      rw [Function.iterate_add_apply, hθ_iter5, hfra]
    have hcong_n : M.congE w (M.f^[n] M.x) M.β := by
      have h1 := congE_iter M hw_good hcong_nk (r + 5)
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hnr5, hθ_iterk] at h1
      exact h1
    refine ⟨M.descend w, M.descend_good w hw_good, (M.descend_cong w n).mp hcong_n, ?_⟩
    intro j hj _ hcongK_j
    have hcongE_j : M.congE w (M.f^[j] M.x) M.β := (M.descend_cong w j).mpr hcongK_j
    by_cases hle : j ≤ n - (r + 5)
    · let t := n - (r + 5) - j
      have h1 := congE_iter M hw_good hcongE_j t
      have ht_add : t + j = n - (r + 5) := Nat.sub_add_cancel hle
      rw [← Function.iterate_add_apply, ht_add] at h1
      have h2 := M.congE_trans w _ _ _ (M.congE_symm w _ _ hcong_nk) h1
      exact hsep_cyc (M.f^[t] M.β) (iterate_in_periodicCycle hp t) h2
    · let m := j - (n - (r + 5))
      have hm1 : 1 ≤ m := by omega
      have hmk : m < r + 5 := by omega
      have h1 := congE_iter M hw_good hcong_nk m
      have hm_add : m + (n - (r + 5)) = j := Nat.sub_add_cancel (Nat.le_of_not_ge hle)
      rw [← Function.iterate_add_apply, hm_add] at h1
      have h2 := M.congE_trans w _ _ _ (M.congE_symm w _ _ h1) hcongE_j
      exact hsep_mid m hm1 hmk h2
  · -- Case 1: β is not periodic
    push Not at hper
    rcases lem_depth5_three_preimages M.f M.hf_surj M.hf_rh M.β M.hβ_nonexc with
      ⟨θ₁, θ₂, θ₃, h12, h13, h23, hθ1, hθ2, hθ3⟩
    let g := g_ppd M.d M.C11
    have hg1 : 1 ≤ g := le_max_left _ _
    have hN1_le : max (max 5 g) (Nat.ceil (4 * (M.d : ℝ) ^ 5 * M.C10 g) + 1) ≤ n :=
      le_trans (le_max_left _ _) hn
    have hmax5g : max 5 g ≤ n := le_trans (le_max_left _ _) hN1_le
    have hgn : g ≤ n := le_trans (le_max_right 5 g) hmax5g
    have hdata := M.case1_vojta_data hper θ₁ θ₂ θ₃ h12 h13 h23 hθ1 hθ2 hθ3 g n hg1 hmax5g hne_n
    have hlb := vojta1D_lower_bound M.vojta1D hdata
    have hdn_gt : 4 * (M.d : ℝ) ^ 5 * M.C10 g < (M.d : ℝ) ^ n := by
      have hceil_le : Nat.ceil (4 * (M.d : ℝ) ^ 5 * M.C10 g) + 1 ≤ n :=
        le_trans (le_max_right _ _) hN1_le
      have h1 : 4 * (M.d : ℝ) ^ 5 * M.C10 g ≤ (Nat.ceil (4 * (M.d : ℝ) ^ 5 * M.C10 g) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (4 * (M.d : ℝ) ^ 5 * M.C10 g) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil_le
      have h3 : (n : ℝ) < (M.d : ℝ) ^ n := nat_lt_pow_real M.hd n
      linarith
    have hdg_gt : 4 * (M.d : ℝ) ^ 5 * M.C11 / ((M.d : ℝ) - 1) < (M.d : ℝ) ^ g := by
      have hceil_le : Nat.ceil (4 * (M.d : ℝ) ^ 5 * M.C11 / ((M.d : ℝ) - 1)) + 1 ≤ g :=
        le_max_right _ _
      have h1 : 4 * (M.d : ℝ) ^ 5 * M.C11 / ((M.d : ℝ) - 1) ≤
          (Nat.ceil (4 * (M.d : ℝ) ^ 5 * M.C11 / ((M.d : ℝ) - 1)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 * (M.d : ℝ) ^ 5 * M.C11 / ((M.d : ℝ) - 1)) : ℝ) + 1 ≤ (g : ℝ) := by
        exact_mod_cast hceil_le
      have h3 : (g : ℝ) < (M.d : ℝ) ^ g := nat_lt_pow_real M.hd g
      linarith
    have hP1_gt : (M.d : ℝ) ^ n * M.u / (4 * (M.d : ℝ) ^ 5) < (M.case1_places g n).sum M.nu := by
      have hdiv : M.C10 g < (M.d : ℝ) ^ n / (4 * (M.d : ℝ) ^ 5) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have h1 : (M.d : ℝ) ^ n * M.u / (M.d : ℝ) ^ 5 / 2 - M.C10 g * M.u >
          (M.d : ℝ) ^ n * M.u / (4 * (M.d : ℝ) ^ 5) := by
        have heq : (M.d : ℝ) ^ n * M.u / (M.d : ℝ) ^ 5 / 2 - M.C10 g * M.u -
            (M.d : ℝ) ^ n * M.u / (4 * (M.d : ℝ) ^ 5) =
            ((M.d : ℝ) ^ n / (4 * (M.d : ℝ) ^ 5) - M.C10 g) * M.u := by ring
        have hpos : 0 < ((M.d : ℝ) ^ n / (4 * (M.d : ℝ) ^ 5) - M.C10 g) * M.u :=
          mul_pos (by linarith) M.hu_pos
        linarith
      linarith
    classical
    let S_old := (M.case1_places g n).filter fun w =>
      ∃ j < n - g, M.f^[j] M.x ≠ M.β ∧ M.congE w (M.f^[j] M.x) M.β
    have hSold_ub : S_old.sum M.nu ≤ (M.d : ℝ) ^ n * M.u / (4 * (M.d : ℝ) ^ 5) := by
      have h1 := M.case1_old_ub g n S_old hg1 hmax5g (fun w hw => Finset.mem_filter.mp hw)
      have hpow_split : (M.d : ℝ) ^ (n - g) * (M.d : ℝ) ^ g = (M.d : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hgn]
      have h2 : M.C11 * M.u * ((M.d : ℝ) ^ (n - g) / ((M.d : ℝ) - 1)) ≤
          (M.d : ℝ) ^ n * M.u / (4 * (M.d : ℝ) ^ 5) := by
        have hdg_pos : (0 : ℝ) < (M.d : ℝ) ^ g := pow_pos hd_pos g
        have hC11_bound : 4 * (M.d : ℝ) ^ 5 * M.C11 < (M.d : ℝ) ^ g * ((M.d : ℝ) - 1) := by
          have := (div_lt_iff₀ hd_sub_pos).mp hdg_gt
          linarith
        have hmul : 4 * (M.d : ℝ) ^ 5 * M.C11 * ((M.d : ℝ) ^ (n - g) * M.u) ≤
            (M.d : ℝ) ^ g * ((M.d : ℝ) - 1) * ((M.d : ℝ) ^ (n - g) * M.u) :=
          mul_le_mul_of_nonneg_right (le_of_lt hC11_bound)
            (mul_nonneg (pow_nonneg (le_of_lt hd_pos) _) (le_of_lt M.hu_pos))
        have hrhs : (M.d : ℝ) ^ g * ((M.d : ℝ) - 1) * ((M.d : ℝ) ^ (n - g) * M.u) =
            (M.d : ℝ) ^ n * M.u * ((M.d : ℝ) - 1) := by
          calc (M.d : ℝ) ^ g * ((M.d : ℝ) - 1) * ((M.d : ℝ) ^ (n - g) * M.u)
              = ((M.d : ℝ) ^ (n - g) * (M.d : ℝ) ^ g) * M.u * ((M.d : ℝ) - 1) := by ring
            _ = (M.d : ℝ) ^ n * M.u * ((M.d : ℝ) - 1) := by rw [hpow_split]
        rw [hrhs] at hmul
        rw [mul_div_assoc', div_le_div_iff₀ hd_sub_pos (by positivity)]
        linarith
      exact le_trans h1 h2
    have hexists_w : ∃ w ∈ M.case1_places g n, w ∉ S_old := by
      by_contra hno
      push Not at hno
      have hsub : M.case1_places g n ⊆ S_old := fun w hw => hno w hw
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => M.hnu_nonneg w)
      linarith
    rcases hexists_w with ⟨w, hw1, hw_not_old⟩
    rcases M.case1_good_and_sep g n w hw1 with ⟨hw_good, hcong_n, hsep_short⟩
    refine ⟨M.descend w, M.descend_good w hw_good, (M.descend_cong w n).mp hcong_n, ?_⟩
    intro j hj hne_j hcongK_j
    have hcongE_j : M.congE w (M.f^[j] M.x) M.β := (M.descend_cong w j).mpr hcongK_j
    by_cases hlt_old : j < n - g
    · exact hw_not_old (Finset.mem_filter.mpr ⟨hw1, ⟨j, hlt_old, hne_j, hcongE_j⟩⟩)
    · let m := n - j
      have hm1 : 1 ≤ m := by omega
      have hmg : m ≤ g := by omega
      have h1 := congE_iter M hw_good hcongE_j m
      have hm_add : m + j = n := Nat.sub_add_cancel (Nat.le_of_lt hj)
      rw [← Function.iterate_add_apply, hm_add] at h1
      have h2 := M.congE_trans w _ _ _ (M.congE_symm w _ _ h1) hcong_n
      exact hsep_short m hm1 hmg h2

end DynSUnits.TrackB
