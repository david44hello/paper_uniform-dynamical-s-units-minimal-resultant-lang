/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DynSUnits.Defs.Core
public import DynSUnits.Defs.Inputs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Global Interpolation, Determinant Telescoping, Product Amplification, and Dynamical Lang (Sections 3--5)

Complete proofs of:
- `lem_prop_interp_k_smallest_proved` (Proposition 3.3 `k`-smallest selection)
- `lem_prop_det_telescoping_proved` (Proposition 4.2 geometric telescoping)
- `thm_1_3_small_points_proved` & `thm_1_3_preper_proved` (Theorem 1.3, parametrized by grid non-vanishing)
- `thm_1_4_part1_dynamical_lang_proved` (Theorem 1.4(1))
- `thm_1_4_part2_bounded_degree_union_proved` (Theorem 1.4(2) / Corollary 5.1)
- `thm_1_4_part3_lattes_proved` (Theorem 1.4(3) / Corollary 5.3)
-/

namespace DynSUnits.TrackA

/-! ### 1. Proposition 3.3 `k`-smallest selection & Proposition 4.2 telescoping -/

/-- Removing a maximum element from a nonempty finite set does not increase the average. -/
private lemma erase_max_avg {Pt : Type*} [DecidableEq Pt]
    (T : Finset Pt) (g : Pt → ℝ) (B_avg : ℝ)
    (hne : T.Nonempty) (havg : T.sum g ≤ (T.card : ℝ) * B_avg) :
    ∃ x ∈ T, (T.erase x).sum g ≤ ((T.erase x).card : ℝ) * B_avg := by
  obtain ⟨x, hxT, hxmax⟩ := Finset.exists_max_image T g hne
  refine ⟨x, hxT, ?_⟩
  have hcard : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hxT
  have hsum : (T.erase x).sum g + g x = T.sum g := Finset.sum_erase_add T g hxT
  have hle_all : (T.erase x).sum g ≤ ((T.erase x).card : ℝ) * g x := by
    calc (T.erase x).sum g
        ≤ (T.erase x).sum (fun _ => g x) :=
          Finset.sum_le_sum (fun y hy => hxmax y (Finset.mem_of_mem_erase hy))
      _ = ((T.erase x).card : ℝ) * g x := by simp
  have hTcard_cast : (T.card : ℝ) = ((T.erase x).card : ℝ) + 1 := by exact_mod_cast hcard.symm
  have hpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hne.card_pos
  -- `(card - 1) * sum(T) ≥ card * sum(T \ {x})` because `sum(T \ {x}) ≤ (card - 1) * g x`.
  have hcross : (T.card : ℝ) * (T.erase x).sum g ≤ ((T.erase x).card : ℝ) * T.sum g := by
    rw [hTcard_cast, ← hsum]
    linarith
  have hmul : (T.card : ℝ) * (T.erase x).sum g ≤ (T.card : ℝ) * (((T.erase x).card : ℝ) * B_avg) := by
    have hnn : (0 : ℝ) ≤ ((T.erase x).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact le_of_mul_le_mul_left hmul hpos

theorem lem_prop_interp_k_smallest_proved {Pt : Type*} [DecidableEq Pt]
    (T : Finset Pt) (g : Pt → ℝ) (k : ℕ) (hk : k ≤ T.card) (B_avg : ℝ)
    (havg : T.sum g ≤ (T.card : ℝ) * B_avg) :
    ∃ S : Finset Pt, S ⊆ T ∧ S.card = k ∧ S.sum g ≤ (k : ℝ) * B_avg := by
  -- Induction on `n = T.card - k`.
  generalize hn : T.card - k = n
  induction n generalizing T with
  | zero =>
      have hcard : T.card = k := by omega
      exact ⟨T, Finset.Subset.refl T, hcard, by rwa [hcard] at havg⟩
  | succ m ih =>
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hxT, havg'⟩ := erase_max_avg T g B_avg hne havg
      have hcard' : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hxT
      obtain ⟨S, hSsub, hScard, hSsum⟩ := ih (T.erase x) (by omega) havg' (by omega)
      exact ⟨S, Finset.Subset.trans hSsub (Finset.erase_subset x T), hScard, hSsum⟩

theorem lem_prop_det_telescoping_proved (d ℓ : ℕ) (hd : 2 ≤ d) :
    (d - 1) * ((Finset.range ℓ).sum fun j => d ^ j) = d ^ ℓ - 1 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      have hpow : 1 ≤ d ^ n := Nat.one_le_pow n d (by omega)
      have hpow1 : 1 ≤ d ^ (n + 1) := Nat.one_le_pow (n + 1) d (by omega)
      have hsub1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Nat.cast_sub (by omega)
      have hsub2 : ((d ^ n - 1 : ℕ) : ℤ) = (d : ℤ) ^ n - 1 := by
        rw [Nat.cast_sub hpow]; push_cast; rfl
      have hsub3 : ((d ^ (n + 1) - 1 : ℕ) : ℤ) = (d : ℤ) ^ (n + 1) - 1 := by
        rw [Nat.cast_sub hpow1]; push_cast; rfl
      zify
      rw [hsub1, hsub2, hsub3, pow_succ]
      ring

/-! ### 2. Explicit Parameter Positivity & Bounds for Theorem 1.3 -/

private lemma A_d_pos (d : ℕ) : 0 < A_d d := by
  unfold A_d; omega

private lemma L_param_pos (d : ℕ) : 0 < L_param d := by
  unfold L_param; omega

private lemma a_param_pos (d : ℕ) : 0 < a_param d := by
  unfold a_param
  have hA : (0 : ℝ) < (A_d d : ℝ) := by exact_mod_cast A_d_pos d
  positivity

private lemma c_d_pos (d : ℕ) (hd : 2 ≤ d) : 0 < c_d d := by
  unfold c_d
  have ha := a_param_pos d
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  positivity

private lemma rho_param_pos (d : ℕ) : 0 < rho_param d := by
  unfold rho_param
  have ha := a_param_pos d
  have hL : (0 : ℝ) < (L_param d : ℝ) := by exact_mod_cast L_param_pos d
  positivity

private lemma two_pow_sub_one_ge_sq : ∀ ℓ : ℕ, 5 ≤ ℓ → ℓ ^ 2 ≤ 2 ^ ℓ - 1 := by
  intro ℓ hℓ
  induction ℓ with
  | zero => omega
  | succ n ih =>
      by_cases hn : n < 5
      · have : n = 4 := by omega
        subst this; decide
      · have h5 : 5 ≤ n := by omega
        have hih := ih h5
        have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]
        have hsq : (n + 1) ^ 2 ≤ 2 * n ^ 2 + 1 := by nlinarith
        omega

private lemma ell_param_bound (d : ℕ) (hd : 2 ≤ d) :
    let ℓ := ell_param d
    5 ≤ ℓ ∧
    (2 * ((d - 1 : ℕ) : ℝ) * (ℓ : ℝ) * (C_param d : ℝ) + 2 * (d : ℝ) * (ℓ : ℝ)) /
      ((d ^ ℓ - 1 : ℕ) : ℝ) ≤ a_param d / 200 := by
  dsimp only
  set ℓ := ell_param d
  have h5 : 5 ≤ ℓ := le_max_left _ _
  have hbig : 800 * d * (C_param d + 1) * A_d d ≤ ℓ := le_max_right _ _
  refine ⟨h5, ?_⟩
  have hpow_ge : ℓ ^ 2 ≤ d ^ ℓ - 1 := by
    calc ℓ ^ 2 ≤ 2 ^ ℓ - 1 := two_pow_sub_one_ge_sq ℓ h5
      _ ≤ d ^ ℓ - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_left hd ℓ) 1
  have hden_pos : (0 : ℝ) < ((d ^ ℓ - 1 : ℕ) : ℝ) := by
    have : 0 < d ^ ℓ - 1 := by nlinarith
    exact_mod_cast this
  have hA_pos : (0 : ℝ) < (A_d d : ℝ) := by exact_mod_cast A_d_pos d
  unfold a_param
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  have h1 : (ℓ : ℝ) ^ 2 ≤ ((d ^ ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast hpow_ge
  have h2 : 800 * (d : ℝ) * ((C_param d : ℝ) + 1) * (A_d d : ℝ) ≤ (ℓ : ℝ) := by
    exact_mod_cast hbig
  have hd_sub : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.sub_le d 1
  have hC_nn : (0 : ℝ) ≤ (C_param d : ℝ) := Nat.cast_nonneg _
  have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
  have hnum_le :
      2 * ((d - 1 : ℕ) : ℝ) * (ℓ : ℝ) * (C_param d : ℝ) + 2 * (d : ℝ) * (ℓ : ℝ) ≤
        2 * (d : ℝ) * ((C_param d : ℝ) + 1) * (ℓ : ℝ) := by
    have hmul : 2 * ((d - 1 : ℕ) : ℝ) * (ℓ : ℝ) * (C_param d : ℝ) ≤
        2 * (d : ℝ) * (ℓ : ℝ) * (C_param d : ℝ) := by gcongr
    linarith
  have hstep1 :
      (2 * ((d - 1 : ℕ) : ℝ) * (ℓ : ℝ) * (C_param d : ℝ) + 2 * (d : ℝ) * (ℓ : ℝ)) *
        (2 * (A_d d : ℝ) * 200) ≤
      (2 * (d : ℝ) * ((C_param d : ℝ) + 1) * (ℓ : ℝ)) * (400 * (A_d d : ℝ)) := by
    have h400 : 2 * (A_d d : ℝ) * 200 = 400 * (A_d d : ℝ) := by ring
    rw [h400]
    exact mul_le_mul_of_nonneg_right hnum_le (by positivity)
  have hstep2 :
      (2 * (d : ℝ) * ((C_param d : ℝ) + 1) * (ℓ : ℝ)) * (400 * (A_d d : ℝ)) ≤ (ℓ : ℝ) ^ 2 := by
    have hrew : (2 * (d : ℝ) * ((C_param d : ℝ) + 1) * (ℓ : ℝ)) * (400 * (A_d d : ℝ)) =
        (800 * (d : ℝ) * ((C_param d : ℝ) + 1) * (A_d d : ℝ)) * (ℓ : ℝ) := by ring
    rw [hrew, sq]
    exact mul_le_mul_of_nonneg_right h2 hℓ_nn
  have hcomb :
      (2 * ((d - 1 : ℕ) : ℝ) * (ℓ : ℝ) * (C_param d : ℝ) + 2 * (d : ℝ) * (ℓ : ℝ)) *
        (2 * (A_d d : ℝ) * 200) ≤ ((d ^ ℓ - 1 : ℕ) : ℝ) := le_trans (le_trans hstep1 hstep2) h1
  have hgoal :
      (2 * ((d - 1 : ℕ) : ℝ) * (ℓ : ℝ) * (C_param d : ℝ) + 2 * (d : ℝ) * (ℓ : ℝ)) * 200 ≤
        (1 / (2 * (A_d d : ℝ))) * ((d ^ ℓ - 1 : ℕ) : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (A_d d : ℝ))]
    linarith
  exact hgoal

/-! ### 3. Distinct-Pair and Distinct-Quadruple Averaging Identities -/

private lemma card_distinctPairs {Pt : Type*} [DecidableEq Pt] (U : Finset Pt) :
    (distinctPairs U).card = U.card * (U.card - 1) := by
  unfold distinctPairs
  rw [Finset.card_filter, Finset.product_eq_sprod, Finset.sum_product]
  have hinner : ∀ a ∈ U, (U.sum fun b => if a ≠ b then 1 else 0) = U.card - 1 := by
    intro a ha
    rw [← Finset.card_filter]
    have hfilt : U.filter (fun b => a ≠ b) = U.erase a := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]
      tauto
    rw [hfilt, Finset.card_erase_of_mem ha]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

private lemma sum_distinctQuads_first_pair {Pt : Type*} [DecidableEq Pt]
    (U : Finset Pt) (g : Pt → Pt → ℝ) :
    (distinctQuads U).sum (fun q => g q.1 q.2.1) =
      (((U.card - 2) * (U.card - 3) : ℕ) : ℝ) * (distinctPairs U).sum (fun p => g p.1 p.2) := by
  -- Fiber `distinctQuads U` over `(q.1, q.2.1) ∈ distinctPairs U`.
  have hfib : (distinctQuads U).sum (fun q => g q.1 q.2.1) =
      (distinctPairs U).sum (fun p =>
        ((distinctQuads U).filter fun q => (q.1, q.2.1) = p).sum (fun _ => g p.1 p.2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : Pt × Pt × Pt × Pt => (q.1, q.2.1))]
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have heq := (Finset.mem_filter.mp hq).2
      have h1 : q.1 = p.1 := congrArg Prod.fst heq
      have h2 : q.2.1 = p.2 := congrArg Prod.snd heq
      rw [h1, h2]
    · intro q hq
      simp only [distinctQuads, distinctPairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.1, hq.1.2.1⟩, hq.2.1⟩
  rw [hfib]
  have hcard_fib : ∀ p ∈ distinctPairs U,
      ((distinctQuads U).filter fun q => (q.1, q.2.1) = p).card = (U.card - 2) * (U.card - 3) := by
    intro p hp
    simp only [distinctPairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hpne⟩
    let U2 := (U.erase p.1).erase p.2
    have hU2_card : U2.card = U.card - 2 := by
      have hp2_mem : p.2 ∈ U.erase p.1 := Finset.mem_erase.mpr ⟨hpne.symm, hp2⟩
      rw [Finset.card_erase_of_mem hp2_mem, Finset.card_erase_of_mem hp1]
      omega
    have hbij : ((distinctQuads U).filter fun q => (q.1, q.2.1) = p).card = (distinctPairs U2).card := by
      refine Finset.card_bij (fun q _ => (q.2.2.1, q.2.2.2)) ?_ ?_ ?_
      · intro q hq
        simp only [distinctQuads, distinctPairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, U2,
          Finset.mem_erase] at hq ⊢
        rcases hq with ⟨⟨⟨_, _, hq3, hq4⟩, _, h13, h14, h23, h24, h34⟩, heq⟩
        have h1 : q.1 = p.1 := congrArg Prod.fst heq
        have h2 : q.2.1 = p.2 := congrArg Prod.snd heq
        rw [h1] at h13 h14
        rw [h2] at h23 h24
        exact ⟨⟨⟨h23.symm, h13.symm, hq3⟩, ⟨h24.symm, h14.symm, hq4⟩⟩, h34⟩
      · intro q₁ hq₁ q₂ hq₂ hpair
        have heq₁ := (Finset.mem_filter.mp hq₁).2
        have heq₂ := (Finset.mem_filter.mp hq₂).2
        exact Prod.ext ((congrArg Prod.fst heq₁).trans (congrArg Prod.fst heq₂).symm)
          (Prod.ext ((congrArg Prod.snd heq₁).trans (congrArg Prod.snd heq₂).symm)
            (Prod.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)))
      · intro r hr
        simp only [distinctPairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, U2, Finset.mem_erase] at hr
        rcases hr with ⟨⟨⟨hr12, hr11, hr1U⟩, ⟨hr22, hr21, hr2U⟩⟩, hrne⟩
        refine ⟨(p.1, p.2, r.1, r.2), ?_, rfl⟩
        simp only [distinctQuads, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
        exact ⟨⟨⟨hp1, hp2, hr1U, hr2U⟩, hpne, hr11.symm, hr21.symm, hr12.symm, hr22.symm, hrne⟩, trivial⟩
    rw [hbij, card_distinctPairs U2, hU2_card]
    have : U.card - 2 - 1 = U.card - 3 := by omega
    rw [this]
  have hsimp : ∀ p ∈ distinctPairs U,
      ((distinctQuads U).filter fun q => (q.1, q.2.1) = p).sum (fun _ => g p.1 p.2) =
        (((U.card - 2) * (U.card - 3) : ℕ) : ℝ) * g p.1 p.2 := by
    intro p hp
    rw [Finset.sum_const, hcard_fib p hp, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hsimp, ← Finset.mul_sum]

private lemma card_distinctQuads {Pt : Type*} [DecidableEq Pt] (U : Finset Pt) :
    (distinctQuads U).card = ((U.card - 2) * (U.card - 3)) * (distinctPairs U).card := by
  have h := sum_distinctQuads_first_pair U (fun _ _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

private lemma sum_distinctQuads_perm {Pt : Type*} [DecidableEq Pt]
    (U : Finset Pt) (f : Pt × Pt × Pt × Pt → Pt × Pt × Pt × Pt)
    (hinv : ∀ q, f (f q) = q)
    (hmem : ∀ q ∈ distinctQuads U, f q ∈ distinctQuads U)
    (g : Pt × Pt × Pt × Pt → ℝ) :
    (distinctQuads U).sum (fun q => g (f q)) = (distinctQuads U).sum g := by
  refine Finset.sum_bij (fun q _ => f q) (fun q hq => hmem q hq) ?_ ?_ (fun _ _ => rfl)
  · intro q₁ _ q₂ _ heq
    have := congrArg f heq
    rwa [hinv, hinv] at this
  · intro q hq
    exact ⟨f q, hmem q hq, hinv q⟩

private lemma avg_Ng_cr_le {Pt E : Type*} [DecidableEq Pt] [Field E] [CharZero E]
    (M : RationalMapModel Pt E) (U : Finset Pt) (hU : 4 ≤ U.card) :
    let Qs := distinctQuads U
    let Ps := distinctPairs U
    (Qs.sum fun q => M.Ng_val (M.cr q.1 q.2.1 q.2.2.1 q.2.2.2)) / (Qs.card : ℝ) ≤
      6 * ((Ps.sum fun p => M.Ng_pair p.1 p.2) / (Ps.card : ℝ)) := by
  dsimp only
  set Qs := distinctQuads U
  set Ps := distinctPairs U
  have hF_pos : (0 : ℝ) < (((U.card - 2) * (U.card - 3) : ℕ) : ℝ) := by
    have : 0 < (U.card - 2) * (U.card - 3) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hPs_pos : (0 : ℝ) < (Ps.card : ℝ) := by
    rw [card_distinctPairs]
    have : 0 < U.card * (U.card - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hQs_card : (Qs.card : ℝ) = (((U.card - 2) * (U.card - 3) : ℕ) : ℝ) * (Ps.card : ℝ) := by
    exact_mod_cast card_distinctQuads U
  have h12 : Qs.sum (fun q => M.Ng_pair q.1 q.2.1) =
      (((U.card - 2) * (U.card - 3) : ℕ) : ℝ) * Ps.sum (fun p => M.Ng_pair p.1 p.2) :=
    sum_distinctQuads_first_pair U M.Ng_pair
  have h13 : Qs.sum (fun q => M.Ng_pair q.1 q.2.2.1) = Qs.sum (fun q => M.Ng_pair q.1 q.2.1) := by
    exact sum_distinctQuads_perm U (fun q => (q.1, q.2.2.1, q.2.1, q.2.2.2))
      (fun _ => rfl) (fun q hq => by
        simp only [distinctQuads, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hq ⊢
        rcases hq with ⟨⟨h1, h2, h3, h4⟩, h12, h13, h14, h23, h24, h34⟩
        exact ⟨⟨h1, h3, h2, h4⟩, h13, h12, h14, h23.symm, h34, h24⟩)
      (fun q => M.Ng_pair q.1 q.2.1)
  have h14 : Qs.sum (fun q => M.Ng_pair q.1 q.2.2.2) = Qs.sum (fun q => M.Ng_pair q.1 q.2.1) := by
    exact sum_distinctQuads_perm U (fun q => (q.1, q.2.2.2, q.2.2.1, q.2.1))
      (fun _ => rfl) (fun q hq => by
        simp only [distinctQuads, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hq ⊢
        rcases hq with ⟨⟨h1, h2, h3, h4⟩, h12, h13, h14, h23, h24, h34⟩
        exact ⟨⟨h1, h4, h3, h2⟩, h14, h13, h12, h34.symm, h24.symm, h23.symm⟩)
      (fun q => M.Ng_pair q.1 q.2.1)
  have h23 : Qs.sum (fun q => M.Ng_pair q.2.1 q.2.2.1) = Qs.sum (fun q => M.Ng_pair q.1 q.2.1) := by
    have hswap := sum_distinctQuads_perm U (fun q => (q.2.2.1, q.2.1, q.1, q.2.2.2))
      (fun _ => rfl) (fun q hq => by
        simp only [distinctQuads, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hq ⊢
        rcases hq with ⟨⟨h1, h2, h3, h4⟩, h12, h13, h14, h23, h24, h34⟩
        exact ⟨⟨h3, h2, h1, h4⟩, h23.symm, h13.symm, h34, h12.symm, h24, h14⟩)
      (fun q => M.Ng_pair q.1 q.2.1)
    simpa [M.Ng_pair_symm] using hswap
  have h24 : Qs.sum (fun q => M.Ng_pair q.2.1 q.2.2.2) = Qs.sum (fun q => M.Ng_pair q.1 q.2.1) := by
    have hswap := sum_distinctQuads_perm U (fun q => (q.2.2.2, q.2.1, q.2.2.1, q.1))
      (fun _ => rfl) (fun q hq => by
        simp only [distinctQuads, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hq ⊢
        rcases hq with ⟨⟨h1, h2, h3, h4⟩, h12, h13, h14, h23, h24, h34⟩
        exact ⟨⟨h4, h2, h3, h1⟩, h24.symm, h34.symm, h14.symm, h23, h12.symm, h13.symm⟩)
      (fun q => M.Ng_pair q.1 q.2.1)
    simpa [M.Ng_pair_symm] using hswap
  have h34 : Qs.sum (fun q => M.Ng_pair q.2.2.1 q.2.2.2) = Qs.sum (fun q => M.Ng_pair q.1 q.2.1) := by
    exact sum_distinctQuads_perm U (fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1))
      (fun _ => rfl) (fun q hq => by
        simp only [distinctQuads, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hq ⊢
        rcases hq with ⟨⟨h1, h2, h3, h4⟩, h12, h13, h14, h23, h24, h34⟩
        exact ⟨⟨h3, h4, h1, h2⟩, h34, h13.symm, h23.symm, h14.symm, h24.symm, h12⟩)
      (fun q => M.Ng_pair q.1 q.2.1)
  have hsum_le : Qs.sum (fun q => M.Ng_val (M.cr q.1 q.2.1 q.2.2.1 q.2.2.2)) ≤
      6 * ((((U.card - 2) * (U.card - 3) : ℕ) : ℝ) * Ps.sum (fun p => M.Ng_pair p.1 p.2)) := by
    have hpt : Qs.sum (fun q => M.Ng_val (M.cr q.1 q.2.1 q.2.2.1 q.2.2.2)) ≤
        Qs.sum (fun q => M.Ng_pair q.1 q.2.1 + M.Ng_pair q.1 q.2.2.1 + M.Ng_pair q.1 q.2.2.2 +
          M.Ng_pair q.2.1 q.2.2.1 + M.Ng_pair q.2.1 q.2.2.2 + M.Ng_pair q.2.2.1 q.2.2.2) := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      simp only [Qs, distinctQuads, Finset.mem_filter] at hq
      rcases hq.2 with ⟨h12', h13', h14', h23', h24', h34'⟩
      exact M.Ng_cr_le _ _ _ _ h12' h13' h14' h23' h24' h34'
    repeat rw [Finset.sum_add_distrib] at hpt
    rw [h13, h14, h23, h24, h34, h12] at hpt
    linarith
  rw [hQs_card]
  have hQs_pos : (0 : ℝ) < (((U.card - 2) * (U.card - 3) : ℕ) : ℝ) * (Ps.card : ℝ) :=
    mul_pos hF_pos hPs_pos
  rw [div_le_iff₀ hQs_pos]
  calc Qs.sum (fun q => M.Ng_val (M.cr q.1 q.2.1 q.2.2.1 q.2.2.2))
      ≤ 6 * ((((U.card - 2) * (U.card - 3) : ℕ) : ℝ) * Ps.sum (fun p => M.Ng_pair p.1 p.2)) := hsum_le
    _ = 6 * (Ps.sum (fun p => M.Ng_pair p.1 p.2) / (Ps.card : ℝ)) *
          ((((U.card - 2) * (U.card - 3) : ℕ) : ℝ) * (Ps.card : ℝ)) := by
        field_simp

/-! ### 4. Theorem 1.3 (`thm:ms`) — Small Points & Morton--Silverman Uniform Boundedness -/

/-- Product amplification step on `(ℙ¹)^m`: given a set `X ⊆ E \ {0, 1}` of
size `> Δ` whose elements all have cross-ratio gap `≥ a M / 4`, grid non-vanishing and
`VojtaProductHyp` force `M ≤ C_{V,0}`. -/
private lemma product_amplification_step {Pt E : Type*} [DecidableEq Pt] [Field E] [CharZero E]
    (hgrid : ∀ {m Δ : ℕ} (P : MvPolynomial (Fin m) ℚ), P ≠ 0 → P.totalDegree ≤ Δ →
      ∀ (X : Finset E), Δ < X.card → ∃ t : Fin m → E, (∀ j, t j ∈ X) ∧ MvPolynomial.aeval t P ≠ 0)
    (M : RationalMapModel Pt E) (X : Finset E)
    (hDelta_lt_X : M.vojta.Delta (m_amp M.d M.D) M.D < X.card)
    (hX_props : ∀ x ∈ X, (x ≠ 0 ∧ x ≠ 1) ∧ a_param M.d * M.M / 4 ≤ M.vojta.hE x / 2 - M.Ng_val x) :
    M.M ≤ (M.vojta.C_V0 (m_amp M.d M.D) M.D : ℝ) := by
  set m := m_amp M.d M.D
  set CV0 := M.vojta.C_V0 m M.D
  obtain ⟨t, htX, htZ⟩ := hgrid (M.vojta.Z_poly m M.D) (M.vojta.Z_poly_ne_zero m M.D)
    (M.vojta.Z_poly_deg m M.D) X hDelta_lt_X
  have ht_ne : ∀ j : Fin m, t j ≠ 0 ∧ t j ≠ 1 := fun j => (hX_props (t j) (htX j)).1
  have ht_gap : ∀ j : Fin m, a_param M.d * M.M / 4 ≤ M.vojta.hE (t j) / 2 - M.Ng_val (t j) :=
    fun j => (hX_props (t j) (htX j)).2
  have hm_pos : 1 ≤ m := by unfold m m_amp; omega
  have hvojta := M.vojta.vojta_prod_base m M.D hm_pos M.hD t (M.tupleDeg_le t) ht_ne htZ
  have hmono := M.vojta.field_enlarge_mono t ht_ne
  have htrunc := M.joint_trunc_le_bad t ht_ne
  have hdisc := M.disc_bound
  have hbad := M.badBudget_le
  have hsum_lb : (m : ℝ) * (a_param M.d * M.M / 4) ≤
      Finset.univ.sum (fun j : Fin m => M.vojta.hE (t j) / 2 - M.Ng_val (t j)) := by
    calc (m : ℝ) * (a_param M.d * M.M / 4)
        = (Finset.univ : Finset (Fin m)).sum (fun _ => a_param M.d * M.M / 4) := by simp
      _ ≤ Finset.univ.sum (fun j : Fin m => M.vojta.hE (t j) / 2 - M.Ng_val (t j)) :=
          Finset.sum_le_sum (fun j _ => ht_gap j)
  have hsum_ub :
      Finset.univ.sum (fun j : Fin m => M.vojta.hE (t j) / 2 - M.Ng_val (t j)) ≤
        ((C_star M.d M.D : ℝ) + (J_param M.d : ℝ)) * M.M + (CV0 : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    linarith
  have hma_gt : ((C_star M.d M.D : ℝ) + (J_param M.d : ℝ) + 1) < (m : ℝ) * a_param M.d / 4 := by
    have hA_pos : (0 : ℝ) < (A_d M.d : ℝ) := by exact_mod_cast A_d_pos M.d
    have hm_cast : (m : ℝ) = 8 * (A_d M.d : ℝ) * ((C_star M.d M.D : ℝ) + (J_param M.d : ℝ) + 1) + 1 := by
      unfold m m_amp; push_cast; ring
    unfold a_param
    rw [hm_cast]
    have hEq : (8 * (A_d M.d : ℝ) * ((C_star M.d M.D : ℝ) + (J_param M.d : ℝ) + 1) + 1) *
        (1 / (2 * (A_d M.d : ℝ))) / 4 =
        ((C_star M.d M.D : ℝ) + (J_param M.d : ℝ) + 1) + 1 / (8 * (A_d M.d : ℝ)) := by
      field_simp
      ring
    rw [hEq]
    have : (0 : ℝ) < 1 / (8 * (A_d M.d : ℝ)) := by positivity
    linarith
  have hM_pos : 0 < M.M := by linarith [M.hM_ge_one]
  have hcomb : (m : ℝ) * (a_param M.d * M.M / 4) ≤
      ((C_star M.d M.D : ℝ) + (J_param M.d : ℝ)) * M.M + (CV0 : ℝ) :=
    le_trans hsum_lb hsum_ub
  have hrew : (m : ℝ) * (a_param M.d * M.M / 4) = ((m : ℝ) * a_param M.d / 4) * M.M := by ring
  rw [hrew] at hcomb
  have hmul_lt : ((C_star M.d M.D : ℝ) + (J_param M.d : ℝ) + 1) * M.M <
      ((m : ℝ) * a_param M.d / 4) * M.M :=
    mul_lt_mul_of_pos_right hma_gt hM_pos
  linarith

/--
Conditional proof of **Theorem 1.3** (`thm:ms`) from `RationalMapModel` and
`hgrid` (`lem_mvpoly_grid_nonvanishing`, proved unconditionally in `AlgebraicCores.lean`).
-/
theorem thm_1_3_small_points_proved {Pt E : Type*} [DecidableEq Pt] [Field E] [CharZero E]
    (hgrid : ∀ {m Δ : ℕ} (P : MvPolynomial (Fin m) ℚ), P ≠ 0 → P.totalDegree ≤ Δ →
      ∀ (X : Finset E), Δ < X.card → ∃ t : Fin m → E, (∀ j, t j ∈ X) ∧ MvPolynomial.aeval t P ≠ 0)
    (M : RationalMapModel Pt E) :
    0 < c_d M.d ∧
    let B_eff := B_eff_formula M.d M.D (M.d ^ ell_param M.d)
      (M.vojta.Delta (m_amp M.d M.D) M.D)
      (M.vojta.C_V0 (m_amp M.d M.D) M.D)
    1 ≤ B_eff ∧
    ∀ T : Finset Pt, (∀ P ∈ T, M.h_hat P ≤ c_d M.d * M.M) → T.card ≤ B_eff := by
  have hcd_pos : 0 < c_d M.d := c_d_pos M.d M.hd
  refine ⟨hcd_pos, ?_, ?_⟩
  · unfold B_eff_formula
    exact le_trans (by omega : 1 ≤ 1 + M.D * (2 * V_param M.d M.D (M.vojta.C_V0 (m_amp M.d M.D) M.D) + 1) ^ (M.D + 1))
      (le_max_right _ _)
  · intro T hT
    set ℓ := ell_param M.d
    set s := M.d ^ ℓ
    set m := m_amp M.d M.D
    set Δ := M.vojta.Delta m M.D
    set CV0 := M.vojta.C_V0 m M.D
    set B_eff := B_eff_formula M.d M.D s Δ CV0
    -- Case 1: `T.card ≤ k + s + 3 + ⌈Δ / ρ⌉`
    by_cases hsmall_T : T.card ≤ k_param M.d + s + 3 + Nat.ceil ((Δ : ℝ) / rho_param M.d)
    · exact le_trans hsmall_T (le_max_left _ _)
    -- Case 2: `T.card > k + s + 3 + ⌈Δ / ρ⌉`, so we prove `M.M ≤ max(2 A_d, CV0)` and apply Northcott.
    have hT_big : k_param M.d + s + 3 + Nat.ceil ((Δ : ℝ) / rho_param M.d) < T.card := by omega
    have hM_bound : M.M ≤ (max (2 * A_d M.d) CV0 : ℕ) := by
      by_cases hM_small : M.M < (2 * A_d M.d : ℕ)
      · have hle : (2 * A_d M.d : ℝ) ≤ ((max (2 * A_d M.d) CV0 : ℕ) : ℝ) := by
          exact_mod_cast le_max_left (2 * A_d M.d) CV0
        have hM_small' : M.M < (2 * A_d M.d : ℝ) := by exact_mod_cast hM_small
        linarith
      · push Not at hM_small
        have hM_ge_2A : (2 * (A_d M.d : ℝ)) ≤ M.M := by exact_mod_cast hM_small
        -- Prove `M.M ≤ CV0` by product amplification on `(ℙ¹)^m`.
        suffices hM_le_CV0 : M.M ≤ (CV0 : ℝ) by
          have hle : (CV0 : ℝ) ≤ ((max (2 * A_d M.d) CV0 : ℕ) : ℝ) := by
            exact_mod_cast le_max_right (2 * A_d M.d) CV0
          linarith
        set U := T ∪ T.image M.f
        have hT_sub_U : T ⊆ U := Finset.subset_union_left
        have hU_ge_T : T.card ≤ U.card := Finset.card_le_card hT_sub_U
        have hk_le_T : k_param M.d ≤ T.card := by omega
        have hs_le_U : s ≤ U.card := by omega
        have h4_le_U : 4 ≤ U.card := by omega
        have hU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
        -- Step A: Every `P ∈ U` has `h_hat P ≤ d * c_d * M` and `h P ≤ (C + 1) * M`.
        have hU_hhat : ∀ P ∈ U, M.h_hat P ≤ (M.d : ℝ) * c_d M.d * M.M := by
          intro P hP
          rcases Finset.mem_union.mp hP with hPT | hPimg
          · have h1 := hT P hPT
            have hd1 : (1 : ℝ) ≤ (M.d : ℝ) := by exact_mod_cast (le_trans (by omega : 1 ≤ 2) M.hd)
            have hnn : 0 ≤ c_d M.d * M.M := mul_nonneg (le_of_lt hcd_pos) (by linarith [M.hM_ge_one])
            nlinarith
          · rcases Finset.mem_image.mp hPimg with ⟨Q, hQT, rfl⟩
            rw [M.h_hat_fun Q]
            have hd_nn : (0 : ℝ) ≤ (M.d : ℝ) := Nat.cast_nonneg _
            nlinarith [hT Q hQT]
        have hU_h : ∀ P ∈ U, M.h P ≤ ((C_param M.d : ℝ) + 1) * M.M := by
          intro P hP
          have hcomp := M.height_comp P
          have hdiff : M.h P - M.h_hat P ≤ (C_param M.d : ℝ) * M.M := (abs_le.mp hcomp).2
          have hhhat := hU_hhat P hP
          have hdcd_le : (M.d : ℝ) * c_d M.d ≤ 1 := by
            unfold c_d a_param
            have hd_pos : (0 : ℝ) < (M.d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) M.hd)
            have hA_ge : (1 : ℝ) ≤ (A_d M.d : ℝ) := by exact_mod_cast A_d_pos M.d
            field_simp
            nlinarith
          have hM_nn : 0 ≤ M.M := by linarith [M.hM_ge_one]
          nlinarith
        -- Step B: Interpolation gives `H ≥ a * M`.
        set Qs := distinctQuads U
        set Ps := distinctPairs U
        set H := (Qs.sum fun q => M.vojta.hE (M.cr q.1 q.2.1 q.2.2.1 q.2.2.2)) / (Qs.card : ℝ)
        have hH_ge : a_param M.d * M.M ≤ H := by
          have hinterp := M.interp_bound T hk_le_T
          dsimp only at hinterp
          have hA_pos : (0 : ℝ) < (A_d M.d : ℝ) := by exact_mod_cast A_d_pos M.d
          unfold a_param
          have h1 : M.M / (A_d M.d : ℝ) ≤ 1 + H := (div_le_iff₀ hA_pos).mpr (by linarith)
          have h2 : (1 : ℝ) ≤ M.M / (2 * (A_d M.d : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          have h3 : 1 / (2 * (A_d M.d : ℝ)) * M.M = M.M / (2 * (A_d M.d : ℝ)) := by ring
          have h4 : M.M / (2 * (A_d M.d : ℝ)) = M.M / (A_d M.d : ℝ) - M.M / (2 * (A_d M.d : ℝ)) := by
            ring
          linarith
        -- Step C: Determinant bound gives `avg*(Ng_pair) ≤ a M / 100`.
        obtain ⟨hℓ5, hℓ_ineq⟩ := ell_param_bound M.d M.hd
        have hdet := M.det_bound ℓ U (by omega) hs_le_U
        dsimp only at hdet
        have havg_hhat : (U.sum M.h_hat) / (U.card : ℝ) ≤ (M.d : ℝ) * c_d M.d * M.M := by
          rw [div_le_iff₀ hU_pos]
          calc U.sum M.h_hat ≤ U.sum (fun _ => (M.d : ℝ) * c_d M.d * M.M) :=
                Finset.sum_le_sum (fun P hP => hU_hhat P hP)
            _ = (U.card : ℝ) * ((M.d : ℝ) * c_d M.d * M.M) := by simp
            _ = (M.d : ℝ) * c_d M.d * M.M * (U.card : ℝ) := by ring
        have hlog_s : Real.log (s : ℝ) ≤ (M.d : ℝ) * (ℓ : ℝ) := by
          have hs_cast : (s : ℝ) = (M.d : ℝ) ^ ℓ := by exact_mod_cast rfl
          rw [hs_cast, Real.log_pow]
          have hd_pos : (0 : ℝ) < (M.d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) M.hd)
          have hlog_d : Real.log (M.d : ℝ) ≤ (M.d : ℝ) := by
            have := Real.log_le_sub_one_of_pos hd_pos
            linarith
          have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
          nlinarith
        have havg_Ng_pair : (Ps.sum fun p => M.Ng_pair p.1 p.2) / (Ps.card : ℝ) ≤
            a_param M.d * M.M / 100 := by
          have hden_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by
            have : 1 < s := by
              calc 1 < 2 ^ 5 := by decide
                _ ≤ M.d ^ ℓ := le_trans (Nat.pow_le_pow_right (by omega) hℓ5) (Nat.pow_le_pow_left M.hd ℓ)
            have : 0 < s - 1 := by omega
            exact_mod_cast this
          have hterm2 :
              (2 * ((M.d - 1 : ℕ) : ℝ) * (ℓ : ℝ) * (C_param M.d : ℝ) * M.M + 2 * Real.log (s : ℝ)) /
                ((s - 1 : ℕ) : ℝ) ≤
              a_param M.d / 200 * M.M := by
            have hnum_le :
                2 * ((M.d - 1 : ℕ) : ℝ) * (ℓ : ℝ) * (C_param M.d : ℝ) * M.M + 2 * Real.log (s : ℝ) ≤
                  (2 * ((M.d - 1 : ℕ) : ℝ) * (ℓ : ℝ) * (C_param M.d : ℝ) + 2 * (M.d : ℝ) * (ℓ : ℝ)) * M.M := by
              have hM1 := M.hM_ge_one
              have hdℓ_nn : (0 : ℝ) ≤ 2 * (M.d : ℝ) * (ℓ : ℝ) := by positivity
              nlinarith
            calc (2 * ((M.d - 1 : ℕ) : ℝ) * (ℓ : ℝ) * (C_param M.d : ℝ) * M.M + 2 * Real.log (s : ℝ)) /
                    ((s - 1 : ℕ) : ℝ)
                ≤ ((2 * ((M.d - 1 : ℕ) : ℝ) * (ℓ : ℝ) * (C_param M.d : ℝ) + 2 * (M.d : ℝ) * (ℓ : ℝ)) * M.M) /
                    ((s - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
              _ = ((2 * ((M.d - 1 : ℕ) : ℝ) * (ℓ : ℝ) * (C_param M.d : ℝ) + 2 * (M.d : ℝ) * (ℓ : ℝ)) /
                    ((s - 1 : ℕ) : ℝ)) * M.M := by ring
              _ ≤ (a_param M.d / 200) * M.M :=
                  mul_le_mul_of_nonneg_right hℓ_ineq (by linarith [M.hM_ge_one])
          have h2dcd : 2 * ((M.d : ℝ) * c_d M.d * M.M) = a_param M.d * M.M / 200 := by
            unfold c_d
            have hd_ne : (M.d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by omega : 0 < 2) M.hd))
            field_simp
            ring
          linarith
        -- Step D: Cross-ratio gap average `≥ 11 a M / 25` and good quadruples `≥ ρ * #Qs`.
        have havg_Ng_cr := avg_Ng_cr_le M U h4_le_U
        dsimp only at havg_Ng_cr
        have hQs_pos : (0 : ℝ) < (Qs.card : ℝ) := by
          rw [card_distinctQuads, card_distinctPairs]
          have : 0 < (U.card - 2) * (U.card - 3) * (U.card * (U.card - 1)) :=
            Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
          exact_mod_cast this
        let gap : Pt × Pt × Pt × Pt → ℝ := fun q =>
          M.vojta.hE (M.cr q.1 q.2.1 q.2.2.1 q.2.2.2) / 2 - M.Ng_val (M.cr q.1 q.2.1 q.2.2.1 q.2.2.2)
        have havg_gap : 11 * a_param M.d * M.M / 25 ≤ (Qs.sum gap) / (Qs.card : ℝ) := by
          have hsplit : (Qs.sum gap) / (Qs.card : ℝ) =
              H / 2 - (Qs.sum fun q => M.Ng_val (M.cr q.1 q.2.1 q.2.2.1 q.2.2.2)) / (Qs.card : ℝ) := by
            dsimp only [gap, H]
            rw [Finset.sum_sub_distrib, ← Finset.sum_div]
            ring
          rw [hsplit]
          linarith
        have hgap_ub : ∀ q ∈ Qs, gap q ≤ (L_param M.d : ℝ) * M.M := by
          intro q hq
          simp only [Qs, distinctQuads, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hq
          rcases hq with ⟨⟨h1, h2, h3, h4⟩, h12, h13, h14, h23, h24, h34⟩
          have hcr := M.cr_height _ _ _ _ h12 h13 h14 h23 h24 h34
          have hNg_nn := M.Ng_val_nonneg (M.cr q.1 q.2.1 q.2.2.1 q.2.2.2)
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          have hL_cast : (L_param M.d : ℝ) = 4 * ((C_param M.d : ℝ) + 1) + 2 := by
            unfold L_param; push_cast; ring
          have hM1 := M.hM_ge_one
          have h1' := hU_h q.1 h1
          have h2' := hU_h q.2.1 h2
          have h3' := hU_h q.2.2.1 h3
          have h4' := hU_h q.2.2.2 h4
          have hLM_nn : 0 ≤ (L_param M.d : ℝ) * M.M := by positivity
          dsimp only [gap]
          nlinarith
        let GoodQ := Qs.filter fun q => a_param M.d * M.M / 4 ≤ gap q
        have hGoodQ_card : rho_param M.d * (Qs.card : ℝ) ≤ (GoodQ.card : ℝ) := by
          by_contra hlt
          push Not at hlt
          have hsum_split : Qs.sum gap = GoodQ.sum gap + (Qs.filter fun q => ¬ a_param M.d * M.M / 4 ≤ gap q).sum gap := by
            exact (Finset.sum_filter_add_sum_filter_not Qs (fun q => a_param M.d * M.M / 4 ≤ gap q) gap).symm
          have hpart1 : GoodQ.sum gap ≤ (GoodQ.card : ℝ) * ((L_param M.d : ℝ) * M.M) := by
            calc GoodQ.sum gap ≤ GoodQ.sum (fun _ => (L_param M.d : ℝ) * M.M) :=
                  Finset.sum_le_sum (fun q hq => hgap_ub q (Finset.mem_of_mem_filter q hq))
              _ = (GoodQ.card : ℝ) * ((L_param M.d : ℝ) * M.M) := by simp
          have hpart2 : (Qs.filter fun q => ¬ a_param M.d * M.M / 4 ≤ gap q).sum gap ≤
              (Qs.card : ℝ) * (a_param M.d * M.M / 4) := by
            calc (Qs.filter fun q => ¬ a_param M.d * M.M / 4 ≤ gap q).sum gap
                ≤ (Qs.filter fun q => ¬ a_param M.d * M.M / 4 ≤ gap q).sum (fun _ => a_param M.d * M.M / 4) := by
                  refine Finset.sum_le_sum (fun q hq => ?_)
                  have hnot := (Finset.mem_filter.mp hq).2
                  dsimp only [gap] at hnot ⊢
                  linarith
              _ = ((Qs.filter fun q => ¬ a_param M.d * M.M / 4 ≤ gap q).card : ℝ) * (a_param M.d * M.M / 4) := by simp
              _ ≤ (Qs.card : ℝ) * (a_param M.d * M.M / 4) := by
                  apply mul_le_mul_of_nonneg_right
                  · exact_mod_cast Finset.card_filter_le _ _
                  · have ha := a_param_pos M.d
                    have hMp : 0 < M.M := by linarith [M.hM_ge_one]
                    positivity
          have hrhoL : rho_param M.d * (L_param M.d : ℝ) = a_param M.d / 8 := by
            unfold rho_param
            have hL_ne : (L_param M.d : ℝ) ≠ 0 := by exact_mod_cast (L_param_pos M.d).ne'
            field_simp
          have hLM_pos : 0 < (L_param M.d : ℝ) * M.M := by
            have hL_pos : (0 : ℝ) < (L_param M.d : ℝ) := by exact_mod_cast L_param_pos M.d
            nlinarith [M.hM_ge_one]
          have htot : Qs.sum gap < (3 * a_param M.d * M.M / 8) * (Qs.card : ℝ) := by
            have h1 : (GoodQ.card : ℝ) * ((L_param M.d : ℝ) * M.M) <
                (rho_param M.d * (Qs.card : ℝ)) * ((L_param M.d : ℝ) * M.M) :=
              mul_lt_mul_of_pos_right hlt hLM_pos
            have h2 : (rho_param M.d * (Qs.card : ℝ)) * ((L_param M.d : ℝ) * M.M) =
                (a_param M.d * M.M / 8) * (Qs.card : ℝ) := by
              calc (rho_param M.d * (Qs.card : ℝ)) * ((L_param M.d : ℝ) * M.M)
                  = (rho_param M.d * (L_param M.d : ℝ)) * M.M * (Qs.card : ℝ) := by ring
                _ = (a_param M.d / 8) * M.M * (Qs.card : ℝ) := by rw [hrhoL]
                _ = (a_param M.d * M.M / 8) * (Qs.card : ℝ) := by ring
            linarith
          have havg_ge_mul : 11 * a_param M.d * M.M / 25 * (Qs.card : ℝ) ≤ Qs.sum gap :=
            (le_div_iff₀ hQs_pos).mp havg_gap
          have haM_pos : 0 < a_param M.d * M.M := mul_pos (a_param_pos M.d) (by linarith [M.hM_ge_one])
          nlinarith
        -- Step E: Pigeonhole over ordered distinct triples `(A, B, C')` to get `X ⊆ E \ {0, 1}` with `|X| > Δ`.
        let Triples := (U.product (U.product U)).filter fun tr =>
          tr.1 ≠ tr.2.1 ∧ tr.1 ≠ tr.2.2 ∧ tr.2.1 ≠ tr.2.2
        have hTriples_card : (Qs.card : ℝ) = (Triples.card : ℝ) * ((U.card - 3 : ℕ) : ℝ) := by
          have hfibT : ∀ tr ∈ Triples,
              (Qs.filter fun q => (q.1, q.2.1, q.2.2.1) = tr).card = U.card - 3 := by
            intro tr htr
            simp only [Triples, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at htr
            rcases htr with ⟨⟨h1, h2, h3⟩, h12, h13, h23⟩
            let U3 := ((U.erase tr.1).erase tr.2.1).erase tr.2.2
            have hU3_card : U3.card = U.card - 3 := by
              have h2m : tr.2.1 ∈ U.erase tr.1 := Finset.mem_erase.mpr ⟨h12.symm, h2⟩
              have h3m : tr.2.2 ∈ (U.erase tr.1).erase tr.2.1 :=
                Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, h3⟩⟩
              rw [Finset.card_erase_of_mem h3m, Finset.card_erase_of_mem h2m, Finset.card_erase_of_mem h1]
              omega
            have hbij : (Qs.filter fun q => (q.1, q.2.1, q.2.2.1) = tr).card = U3.card := by
              refine Finset.card_bij (fun q _ => q.2.2.2) ?_ ?_ ?_
              · intro q hq
                simp only [Qs, distinctQuads, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, U3, Finset.mem_erase] at hq ⊢
                rcases hq with ⟨⟨⟨_, _, _, hq4⟩, _, _, h14, _, h24, h34⟩, heq⟩
                have e1 : q.1 = tr.1 := congrArg Prod.fst heq
                have e2 : q.2.1 = tr.2.1 := congrArg (fun x => x.2.1) heq
                have e3 : q.2.2.1 = tr.2.2 := congrArg (fun x => x.2.2) heq
                rw [e1] at h14
                rw [e2] at h24
                rw [e3] at h34
                exact ⟨h34.symm, h24.symm, h14.symm, hq4⟩
              · intro q₁ hq₁ q₂ hq₂ h4
                have e₁ := (Finset.mem_filter.mp hq₁).2
                have e₂ := (Finset.mem_filter.mp hq₂).2
                exact Prod.ext ((congrArg Prod.fst e₁).trans (congrArg Prod.fst e₂).symm)
                  (Prod.ext ((congrArg (fun x => x.2.1) e₁).trans (congrArg (fun x => x.2.1) e₂).symm)
                    (Prod.ext ((congrArg (fun x => x.2.2) e₁).trans (congrArg (fun x => x.2.2) e₂).symm) h4))
              · intro P hP
                simp only [U3, Finset.mem_erase] at hP
                rcases hP with ⟨h34, h24, h14, hPU⟩
                refine ⟨(tr.1, tr.2.1, tr.2.2, P), ?_, rfl⟩
                simp only [Qs, distinctQuads, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
                exact ⟨⟨⟨h1, h2, h3, hPU⟩, h12, h13, h14.symm, h23, h24.symm, h34.symm⟩, trivial⟩
            rw [hbij, hU3_card]
          have hsumQ : Qs.card = Triples.sum (fun tr => (Qs.filter fun q => (q.1, q.2.1, q.2.2.1) = tr).card) := by
            have h := Finset.sum_fiberwise_of_maps_to (s := Qs) (t := Triples)
              (g := fun q : Pt × Pt × Pt × Pt => (q.1, q.2.1, q.2.2.1)) (f := fun _ => (1 : ℕ)) (by
                intro q hq
                simp only [Qs, distinctQuads, Triples, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hq ⊢
                exact ⟨⟨hq.1.1, hq.1.2.1, hq.1.2.2.1⟩, hq.2.1, hq.2.2.1, hq.2.2.2.2.1⟩)
            simpa using h.symm
          rw [Finset.sum_congr rfl hfibT, Finset.sum_const, smul_eq_mul] at hsumQ
          exact_mod_cast hsumQ
        have hGoodQ_sum : GoodQ.card =
            Triples.sum (fun tr => (GoodQ.filter fun q => (q.1, q.2.1, q.2.2.1) = tr).card) := by
          have h := Finset.sum_fiberwise_of_maps_to (s := GoodQ) (t := Triples)
            (g := fun q : Pt × Pt × Pt × Pt => (q.1, q.2.1, q.2.2.1)) (f := fun _ => (1 : ℕ)) (by
              intro q hq
              have hqQ := Finset.mem_of_mem_filter q hq
              simp only [Qs, distinctQuads, Triples, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hqQ ⊢
              exact ⟨⟨hqQ.1.1, hqQ.1.2.1, hqQ.1.2.2.1⟩, hqQ.2.1, hqQ.2.2.1, hqQ.2.2.2.2.1⟩)
          simpa using h.symm
        have hTriples_ne : Triples.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hQs0 : (Qs.card : ℝ) = 0 := by simpa [hempty] using hTriples_card
          linarith
        obtain ⟨tr, htrT, htr_good⟩ : ∃ tr ∈ Triples,
            rho_param M.d * ((U.card - 3 : ℕ) : ℝ) ≤
              ((GoodQ.filter fun q => (q.1, q.2.1, q.2.2.1) = tr).card : ℝ) := by
          by_contra hnone
          push Not at hnone
          have hsum_lt : (GoodQ.card : ℝ) < (Triples.card : ℝ) * (rho_param M.d * ((U.card - 3 : ℕ) : ℝ)) := by
            rw [hGoodQ_sum, Nat.cast_sum]
            calc Triples.sum (fun tr => ((GoodQ.filter fun q => (q.1, q.2.1, q.2.2.1) = tr).card : ℝ))
                < Triples.sum (fun _ => rho_param M.d * ((U.card - 3 : ℕ) : ℝ)) :=
                  Finset.sum_lt_sum_of_nonempty hTriples_ne (fun tr htr => hnone tr htr)
              _ = (Triples.card : ℝ) * (rho_param M.d * ((U.card - 3 : ℕ) : ℝ)) := by simp
          rw [hTriples_card] at hGoodQ_card
          linarith
        -- Image of fourth points under `cr tr.1 tr.2.1 tr.2.2` gives `X : Finset E` with `Δ < X.card`.
        let GoodF := GoodQ.filter fun q => (q.1, q.2.1, q.2.2.1) = tr
        classical
        let X : Finset E := GoodF.image (fun q => M.cr q.1 q.2.1 q.2.2.1 q.2.2.2)
        have hX_card : X.card = GoodF.card := by
          refine Finset.card_image_of_injOn ?_
          intro q₁ hq₁ q₂ hq₂ hcr_eq
          have e₁ := (Finset.mem_filter.mp hq₁).2
          have e₂ := (Finset.mem_filter.mp hq₂).2
          have hq₁Q := Finset.mem_of_mem_filter q₁ (Finset.mem_of_mem_filter q₁ hq₁)
          have hq₂Q := Finset.mem_of_mem_filter q₂ (Finset.mem_of_mem_filter q₂ hq₂)
          simp only [Qs, distinctQuads, Finset.mem_filter] at hq₁Q hq₂Q
          rcases hq₁Q.2 with ⟨h12, h13, h14, h23, h24, h34⟩
          rcases hq₂Q.2 with ⟨_, _, h14', _, h24', h34'⟩
          have e1 : q₁.1 = q₂.1 := (congrArg Prod.fst e₁).trans (congrArg Prod.fst e₂).symm
          have e2 : q₁.2.1 = q₂.2.1 := (congrArg (fun x => x.2.1) e₁).trans (congrArg (fun x => x.2.1) e₂).symm
          have e3 : q₁.2.2.1 = q₂.2.2.1 := (congrArg (fun x => x.2.2) e₁).trans (congrArg (fun x => x.2.2) e₂).symm
          dsimp only at hcr_eq
          rw [← e1, ← e2, ← e3] at hcr_eq
          rw [← e1] at h14'
          rw [← e2] at h24'
          rw [← e3] at h34'
          have e4 : q₁.2.2.2 = q₂.2.2.2 := M.cr_inj _ _ _ _ _ h12 h13 h23 h14 h24 h34 h14' h24' h34' hcr_eq
          exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
        have hDelta_lt_X : Δ < X.card := by
          have hrho_pos := rho_param_pos M.d
          have hceil : (Δ : ℝ) / rho_param M.d ≤ (Nat.ceil ((Δ : ℝ) / rho_param M.d) : ℝ) :=
            Nat.le_ceil _
          have hU3 : (Nat.ceil ((Δ : ℝ) / rho_param M.d) : ℝ) < ((U.card - 3 : ℕ) : ℝ) := by
            have : Nat.ceil ((Δ : ℝ) / rho_param M.d) < U.card - 3 := by omega
            exact_mod_cast this
          have hDelta_lt_real : (Δ : ℝ) < (X.card : ℝ) := by
            rw [hX_card]
            have h1 : (Δ : ℝ) ≤ rho_param M.d * (Nat.ceil ((Δ : ℝ) / rho_param M.d) : ℝ) := by
              have := (div_le_iff₀ hrho_pos).mp hceil
              linarith
            have h2 : rho_param M.d * (Nat.ceil ((Δ : ℝ) / rho_param M.d) : ℝ) <
                rho_param M.d * ((U.card - 3 : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_left hU3 hrho_pos
            linarith
          exact_mod_cast hDelta_lt_real
        -- Step F: Product amplification forces `M ≤ CV0`!
        refine product_amplification_step @hgrid M X hDelta_lt_X ?_
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨q, hqF, rfl⟩
        have hqG := Finset.mem_of_mem_filter q hqF
        have hqQ := Finset.mem_of_mem_filter q hqG
        have hqgap := (Finset.mem_filter.mp hqG).2
        simp only [Qs, distinctQuads, Finset.mem_filter] at hqQ
        rcases hqQ.2 with ⟨h12, h13, h14, h23, h24, h34⟩
        exact ⟨M.cr_ne01 _ _ _ _ h12 h13 h14 h23 h24 h34, hqgap⟩
    -- Apply Northcott counting bound!
    have hT_height : ∀ P ∈ T, M.h P ≤ (H0_param M.d CV0 : ℝ) := by
      intro P hP
      have hcomp := (abs_le.mp (M.height_comp P)).2
      have hhat := hT P hP
      have hcd_le_one : c_d M.d ≤ 1 := by
        unfold c_d a_param
        have hA_ge : (1 : ℝ) ≤ (A_d M.d : ℝ) := by exact_mod_cast A_d_pos M.d
        have hd_ge : (2 : ℝ) ≤ (M.d : ℝ) := by exact_mod_cast M.hd
        rw [div_le_one (by positivity), div_le_iff₀ (by positivity)]
        nlinarith
      have hH0_cast : (H0_param M.d CV0 : ℝ) = ((C_param M.d : ℝ) + 1) * ((max (2 * A_d M.d) CV0 : ℕ) : ℝ) := by
        unfold H0_param; push_cast; ring
      rw [hH0_cast]
      have hC_nn : (0 : ℝ) ≤ (C_param M.d : ℝ) + 1 := by positivity
      have hM_nn : 0 ≤ M.M := by linarith [M.hM_ge_one]
      nlinarith
    exact le_trans (M.northcott_count T CV0 hT_height) (le_max_right _ _)

theorem thm_1_3_preper_proved {Pt E : Type*} [DecidableEq Pt] [Field E] [CharZero E]
    (M : RationalMapModel Pt E) (B_eff : ℕ)
    (hsmall : ∀ T : Finset Pt, (∀ P ∈ T, M.h_hat P ≤ c_d M.d * M.M) → T.card ≤ B_eff) :
    ∀ T : Finset Pt, (∀ P ∈ T, IsPrePer M.f P) → T.card ≤ B_eff := by
  intro T hT
  apply hsmall T
  intro P hP
  rw [(M.h_hat_zero_iff_preper P).mpr (hT P hP)]
  exact mul_nonneg (le_of_lt (c_d_pos M.d M.hd)) (by linarith [M.hM_ge_one])

/-! ### 5. Theorem 1.4(1)--(3) (`thm:dl`, `cor:union`, `cor:lattes`) -/

private lemma h_hat_iterate {Pt E : Type*} [DecidableEq Pt] [Field E] [CharZero E]
    (M : RationalMapModel Pt E) (P : Pt) :
    ∀ j : ℕ, M.h_hat (M.f^[j] P) = (M.d : ℝ) ^ j * M.h_hat P
  | 0 => by simp
  | j + 1 => by
      rw [Function.iterate_succ_apply', M.h_hat_fun, h_hat_iterate M P j, pow_succ]
      ring

private lemma wandering_iterates_inj {α : Type*} (f : α → α) (P : α)
    (hwand : IsWandering f P) : Function.Injective (fun j : ℕ => f^[j] P) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  apply hwand
  have haux : ∀ a b : ℕ, a < b → f^[a] P = f^[b] P → IsPrePer f P := by
    intro a b hlt hab
    let k := b - a
    have hk_pos : 0 < k := by omega
    have hper : ∀ m : ℕ, f^[a + m] P = f^[a + m % k] P := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
          by_cases hmk : m < k
          · rw [Nat.mod_eq_of_lt hmk]
          · have hm_ge : k ≤ m := by omega
            have hstep : f^[a + m] P = f^[a + (m - k)] P := by
              have h1 : a + m = (m - k) + b := by omega
              have h2 : a + (m - k) = (m - k) + a := by omega
              rw [h1, h2, Function.iterate_add_apply, Function.iterate_add_apply, hab]
            rw [hstep, ih (m - k) (by omega)]
            have hmod : (m - k) % k = m % k := by
              have hadd := Nat.add_mod_right (m - k) k
              rw [Nat.sub_add_cancel hm_ge] at hadd
              exact hadd.symm
            rw [hmod]
    have hsub : forwardOrbit f P ⊆ (fun n => f^[n] P) '' {n : ℕ | n < a + k} := by
      rintro y ⟨n, rfl⟩
      by_cases hna : n < a
      · exact ⟨n, by change n < a + k; omega, rfl⟩
      · have hmod := hper (n - a)
        have hna_eq : a + (n - a) = n := by omega
        rw [hna_eq] at hmod
        refine ⟨a + (n - a) % k, ?_, hmod.symm⟩
        change a + (n - a) % k < a + k
        have := Nat.mod_lt (n - a) hk_pos
        omega
    exact ((Set.finite_lt_nat (a + k)).image (fun n => f^[n] P)).subset hsub
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux i j hlt hij
  · exact haux j i hgt hij.symm

theorem thm_1_4_part1_dynamical_lang_proved {Pt E : Type*} [DecidableEq Pt] [Field E] [CharZero E]
    (M : RationalMapModel Pt E) (B_eff : ℕ)
    (hsmall : ∀ T : Finset Pt, (∀ P ∈ T, M.h_hat P ≤ c_d M.d * M.M) → T.card ≤ B_eff) :
    0 < kappa_eff M.d B_eff ∧
    let κ' := kappa_eff M.d B_eff / max M.C_mod ((M.D : ℝ) * (J_param M.d : ℝ))
    0 < κ' ∧
    ∀ P : Pt, IsWandering M.f P →
      kappa_eff M.d B_eff * M.M < M.h_hat P ∧
      κ' * max 1 (max M.h_mod M.logNormR) ≤ kappa_eff M.d B_eff * M.M := by
  have hd_pos : (0 : ℝ) < (M.d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) M.hd)
  have hκ_pos : 0 < kappa_eff M.d B_eff := by
    unfold kappa_eff
    have hcd := c_d_pos M.d M.hd
    positivity
  have hden_pos : 0 < max M.C_mod ((M.D : ℝ) * (J_param M.d : ℝ)) :=
    lt_of_lt_of_le (by linarith [M.hC_mod_ge_one]) (le_max_left _ _)
  refine ⟨hκ_pos, div_pos hκ_pos hden_pos, ?_⟩
  intro P hwand
  constructor
  · -- `P, f(P), ..., f^[B_eff](P)` are `B_eff + 1` distinct points; not all have `h_hat ≤ c_d M`.
    let orb := (Finset.range (B_eff + 1)).image (fun j => M.f^[j] P)
    have horb_card : orb.card = B_eff + 1 := by
      rw [Finset.card_image_of_injective _ (wandering_iterates_inj M.f P hwand), Finset.card_range]
    have hex : ∃ j < B_eff + 1, c_d M.d * M.M < M.h_hat (M.f^[j] P) := by
      by_contra hnone
      push Not at hnone
      have hle := hsmall orb (fun Q hQ => by
        rcases Finset.mem_image.mp hQ with ⟨j, hj, rfl⟩
        exact hnone j (Finset.mem_range.mp hj))
      omega
    rcases hex with ⟨j, hj, hgt⟩
    rw [h_hat_iterate M P j] at hgt
    have hj_le : j ≤ B_eff := by omega
    have hpow_le : (M.d : ℝ) ^ j ≤ (M.d : ℝ) ^ B_eff := by
      have : M.d ^ j ≤ M.d ^ B_eff := Nat.pow_le_pow_right (le_trans (by omega : 1 ≤ 2) M.hd) hj_le
      exact_mod_cast this
    have hh_nn := M.h_hat_nonneg P
    have hgtB : c_d M.d * M.M < (M.d : ℝ) ^ B_eff * M.h_hat P := by nlinarith
    unfold kappa_eff
    have hpow_pos : (0 : ℝ) < (M.d : ℝ) ^ B_eff := by positivity
    calc c_d M.d * ((M.d : ℝ) ^ B_eff)⁻¹ * M.M
        = (c_d M.d * M.M) / (M.d : ℝ) ^ B_eff := by ring
      _ < ((M.d : ℝ) ^ B_eff * M.h_hat P) / (M.d : ℝ) ^ B_eff :=
          div_lt_div_of_pos_right hgtB hpow_pos
      _ = M.h_hat P := by field_simp
  · -- `κ' * max(1, h_mod, logNormR) ≤ κ_eff * M`
    have hmax_le : max 1 (max M.h_mod M.logNormR) ≤
        max M.C_mod ((M.D : ℝ) * (J_param M.d : ℝ)) * M.M := by
      have hM_nn : 0 ≤ M.M := by linarith [M.hM_ge_one]
      have hmod := M.moduli_comp
      have h1 : (1 : ℝ) ≤ M.C_mod * M.M := le_trans (le_max_left 1 M.h_mod) hmod
      have h2 : M.h_mod ≤ M.C_mod * M.M := le_trans (le_max_right 1 M.h_mod) hmod
      have hdeg_pos : (0 : ℝ) < (M.degK : ℝ) := by exact_mod_cast M.hdegK_pos
      have hdeg_le : (M.degK : ℝ) ≤ (M.D : ℝ) := by exact_mod_cast M.hdegK_le
      have hres1 : M.logNormR ≤ (M.degK : ℝ) * ((J_param M.d : ℝ) * M.M) := by
        have := (div_le_iff₀ hdeg_pos).mp M.min_res_bound
        linarith
      have hJ_nn : (0 : ℝ) ≤ (J_param M.d : ℝ) * M.M := by positivity
      have h3 : M.logNormR ≤ ((M.D : ℝ) * (J_param M.d : ℝ)) * M.M := by nlinarith
      refine max_le ?_ (max_le ?_ ?_)
      · exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn)
      · exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn)
      · exact le_trans h3 (mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn)
    calc (kappa_eff M.d B_eff / max M.C_mod ((M.D : ℝ) * (J_param M.d : ℝ))) *
            max 1 (max M.h_mod M.logNormR)
        ≤ (kappa_eff M.d B_eff / max M.C_mod ((M.D : ℝ) * (J_param M.d : ℝ))) *
            (max M.C_mod ((M.D : ℝ) * (J_param M.d : ℝ)) * M.M) :=
          mul_le_mul_of_nonneg_left hmax_le (le_of_lt (div_pos hκ_pos hden_pos))
      _ = kappa_eff M.d B_eff * M.M := by field_simp

theorem thm_1_4_part2_bounded_degree_union_proved {Pt : Type*} [DecidableEq Pt]
    (U : BoundedDegreeUnionModel Pt) :
    (∀ P ∈ U.qualifying, IsPrePer U.f P) ∧
    U.qualifying.card ≤ unionRootCount U.d U.Be := by
  have hall_preper : ∀ P ∈ U.qualifying, IsPrePer U.f P := by
    intro P hP
    by_contra hwand
    have hgt := U.dl_over_KP P hP hwand
    have hle := U.qual_bound P hP
    linarith
  refine ⟨hall_preper, ?_⟩
  have hcov : U.qualifying ⊆
      (Finset.Icc 1 U.Be).biUnion fun i =>
        (Finset.range i).biUnion fun j =>
          U.qualifying.filter fun P => U.f^[i] P = U.f^[j] P := by
    intro P hP
    obtain ⟨i, j, hji, hiBe, heq⟩ := U.orbit_le_Be P hP (hall_preper P hP)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, hiBe⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hji, ?_⟩
    exact Finset.mem_filter.mpr ⟨hP, heq⟩
  calc U.qualifying.card
      ≤ ((Finset.Icc 1 U.Be).biUnion fun i =>
          (Finset.range i).biUnion fun j =>
            U.qualifying.filter fun P => U.f^[i] P = U.f^[j] P).card := Finset.card_le_card hcov
    _ ≤ (Finset.Icc 1 U.Be).sum fun i =>
          ((Finset.range i).biUnion fun j =>
            U.qualifying.filter fun P => U.f^[i] P = U.f^[j] P).card := Finset.card_biUnion_le
    _ ≤ (Finset.Icc 1 U.Be).sum fun i =>
          (Finset.range i).sum fun j =>
            (U.qualifying.filter fun P => U.f^[i] P = U.f^[j] P).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    _ ≤ unionRootCount U.d U.Be := by
          unfold unionRootCount
          refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))
          exact U.root_count_le i j (Finset.mem_range.mp hj) (Finset.mem_Icc.mp hi).2

theorem thm_1_4_part3_lattes_proved {EPt Pt : Type*} [DecidableEq EPt] [DecidableEq Pt]
    (L : EllipticLattesModel EPt Pt) :
    (∀ S : Finset EPt, (∀ P ∈ S, L.isTorsion P) → S.card ≤ 2 * L.B4) ∧
    0 < kappa_ell_formula L.D L.B4 L.C_j L.C_disc ∧
    ∀ P : EPt, ¬ L.isTorsion P →
      kappa_ell_formula L.D L.B4 L.C_j L.C_disc * max 1 (max L.h_j L.logNormD) ≤ L.h_hat_E P := by
  have hκ4_pos : 0 < kappa_eff 4 L.B4 := by
    unfold kappa_eff
    have hcd := c_d_pos 4 (by omega)
    positivity
  have hD_pos : (0 : ℝ) < (L.D : ℝ) := by exact_mod_cast L.hD
  have hκell_pos : 0 < kappa_ell_formula L.D L.B4 L.C_j L.C_disc := by
    unfold kappa_ell_formula
    have hC_j := L.hC_j_pos
    have hC_disc := L.hC_disc_pos
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨?_, hκell_pos, ?_⟩
  · intro S hS
    have hfib : S.card =
        (S.image L.xCoord).sum (fun y => (S.filter fun P => L.xCoord P = y).card) := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image L.xCoord)
        (g := L.xCoord) (f := fun _ => (1 : ℕ)) (fun P hP => Finset.mem_image_of_mem L.xCoord hP)
      simpa using h1.symm
    have himg_le : (S.image L.xCoord).card ≤ L.B4 := by
      apply L.preper_bound (S.image L.xCoord)
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨P, hPS, rfl⟩
      exact (L.torsion_preper P).mp (hS P hPS)
    rw [hfib]
    calc (S.image L.xCoord).sum (fun y => (S.filter fun P => L.xCoord P = y).card)
        ≤ (S.image L.xCoord).sum (fun _ => 2) :=
          Finset.sum_le_sum (fun y _ => L.xCoord_two_to_one S y)
      _ = (S.image L.xCoord).card * 2 := by simp
      _ ≤ L.B4 * 2 := Nat.mul_le_mul_right 2 himg_le
      _ = 2 * L.B4 := by ring
  · intro P hnt
    have hdl := L.dl_bound P hnt
    rw [L.h_hat_rel P] at hdl
    set u := L.h_hat_E P
    have hM_lt : L.M < (2 / kappa_eff 4 L.B4) * u := by
      have h1 : L.M * kappa_eff 4 L.B4 < 2 * u := by linarith
      have h2 : L.M < (2 * u) / kappa_eff 4 L.B4 := (lt_div_iff₀ hκ4_pos).mpr h1
      have h3 : (2 * u) / kappa_eff 4 L.B4 = (2 / kappa_eff 4 L.B4) * u := by ring
      linarith
    have hM_plus_u : L.M + u ≤ (2 / kappa_eff 4 L.B4 + 1) * u := by linarith
    have hfac_pos : 0 < 2 / kappa_eff 4 L.B4 + 1 := by positivity
    have hu_pos : 0 < u := by
      have h1 := L.hM_ge_one
      nlinarith
    have h1 : kappa_ell_formula L.D L.B4 L.C_j L.C_disc * 1 ≤ u := by
      have hκle : kappa_ell_formula L.D L.B4 L.C_j L.C_disc ≤ kappa_eff 4 L.B4 / 2 :=
        min_le_left _ _
      have h1_le : kappa_eff 4 L.B4 / 2 ≤ u := by
        have := L.hM_ge_one
        nlinarith
      linarith
    have h2 : kappa_ell_formula L.D L.B4 L.C_j L.C_disc * L.h_j ≤ u := by
      have hκle : kappa_ell_formula L.D L.B4 L.C_j L.C_disc ≤
          1 / (L.C_j * (2 / kappa_eff 4 L.B4 + 1)) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hC_j := L.hC_j_pos
      have hj := L.h_j_le P hnt
      have hj_le : L.h_j ≤ L.C_j * (2 / kappa_eff 4 L.B4 + 1) * u := by
        calc L.h_j ≤ L.C_j * (L.M + u) := hj
          _ ≤ L.C_j * ((2 / kappa_eff 4 L.B4 + 1) * u) :=
              mul_le_mul_of_nonneg_left hM_plus_u (le_of_lt hC_j)
          _ = L.C_j * (2 / kappa_eff 4 L.B4 + 1) * u := by ring
      have hden_pos : 0 < L.C_j * (2 / kappa_eff 4 L.B4 + 1) := by positivity
      by_cases hj0 : 0 ≤ L.h_j
      · calc kappa_ell_formula L.D L.B4 L.C_j L.C_disc * L.h_j
            ≤ (1 / (L.C_j * (2 / kappa_eff 4 L.B4 + 1))) * L.h_j :=
              mul_le_mul_of_nonneg_right hκle hj0
          _ ≤ (1 / (L.C_j * (2 / kappa_eff 4 L.B4 + 1))) * (L.C_j * (2 / kappa_eff 4 L.B4 + 1) * u) :=
              mul_le_mul_of_nonneg_left hj_le (by positivity)
          _ = u := by field_simp
      · have : kappa_ell_formula L.D L.B4 L.C_j L.C_disc * L.h_j ≤ 0 := by nlinarith
        linarith
    have h3 : kappa_ell_formula L.D L.B4 L.C_j L.C_disc * L.logNormD ≤ u := by
      have hκle : kappa_ell_formula L.D L.B4 L.C_j L.C_disc ≤
          1 / ((L.D : ℝ) * L.C_disc * (2 / kappa_eff 4 L.B4 + 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hC_disc := L.hC_disc_pos
      have hdeg_pos : (0 : ℝ) < (L.degK : ℝ) := by exact_mod_cast L.hdegK_pos
      have hdeg_le : (L.degK : ℝ) ≤ (L.D : ℝ) := by exact_mod_cast L.hdegK_le
      have hdisc1 : L.logNormD ≤ (L.degK : ℝ) * (L.C_disc * (L.M + u)) := by
        have := (div_le_iff₀ hdeg_pos).mp (L.disc_le P hnt)
        linarith
      have hMu_nn : 0 ≤ L.C_disc * (L.M + u) := by nlinarith [L.hM_ge_one]
      have hdisc_le : L.logNormD ≤ (L.D : ℝ) * L.C_disc * (2 / kappa_eff 4 L.B4 + 1) * u := by
        calc L.logNormD ≤ (L.degK : ℝ) * (L.C_disc * (L.M + u)) := hdisc1
          _ ≤ (L.D : ℝ) * (L.C_disc * (L.M + u)) := mul_le_mul_of_nonneg_right hdeg_le hMu_nn
          _ ≤ (L.D : ℝ) * (L.C_disc * ((2 / kappa_eff 4 L.B4 + 1) * u)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_plus_u (le_of_lt hC_disc)) (le_of_lt hD_pos)
          _ = (L.D : ℝ) * L.C_disc * (2 / kappa_eff 4 L.B4 + 1) * u := by ring
      have hden_pos : 0 < (L.D : ℝ) * L.C_disc * (2 / kappa_eff 4 L.B4 + 1) := by positivity
      by_cases hd0 : 0 ≤ L.logNormD
      · calc kappa_ell_formula L.D L.B4 L.C_j L.C_disc * L.logNormD
            ≤ (1 / ((L.D : ℝ) * L.C_disc * (2 / kappa_eff 4 L.B4 + 1))) * L.logNormD :=
              mul_le_mul_of_nonneg_right hκle hd0
          _ ≤ (1 / ((L.D : ℝ) * L.C_disc * (2 / kappa_eff 4 L.B4 + 1))) *
                ((L.D : ℝ) * L.C_disc * (2 / kappa_eff 4 L.B4 + 1) * u) :=
              mul_le_mul_of_nonneg_left hdisc_le (by positivity)
          _ = u := by field_simp
      · have : kappa_ell_formula L.D L.B4 L.C_j L.C_disc * L.logNormD ≤ 0 := by nlinarith
        linarith
    rw [mul_max_of_nonneg _ _ (le_of_lt hκell_pos), mul_max_of_nonneg _ _ (le_of_lt hκell_pos)]
    exact max_le h1 (max_le h2 h3)

end DynSUnits.TrackA
