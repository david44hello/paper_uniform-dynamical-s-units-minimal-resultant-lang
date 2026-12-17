/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DynSUnits.Defs.Core
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pure-Mathlib Core Engines and Sharpness Remarks

Unconditional proofs of:
- `lem_sign_cancellation`
- `thm_probabilistic_row_sparsification`
- `lem_upper_triangular_rank`
- `lem_mvpoly_grid_nonvanishing`
- `lem_mobius_infinite_order`
- `lem_plucker_proximity`
- `lem_lattes_algebraic_identities`
- `rem_coset_sharpness`
- `rem_skew_sharpness`
-/

namespace DynSUnits.TrackB

/-! ### 1. Sign-Cancellation Inequality -/

theorem lem_sign_cancellation {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) :
    s.sum (fun a => |c a|) - |s.sum c| ≤
      s.sum (fun a => (s.erase a).sum (fun b => min |c a| |c b|)) := by
  let P := s.filter fun a => 0 ≤ c a
  let N := s.filter fun a => ¬ (0 ≤ c a)
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro a haP haN
    exact (Finset.mem_filter.mp haN).2 (Finset.mem_filter.mp haP).2
  have hsum_abs : s.sum (fun a => |c a|) = P.sum (fun a => |c a|) + N.sum (fun a => |c a|) :=
    (Finset.sum_filter_add_sum_filter_not s (fun a => 0 ≤ c a) (fun a => |c a|)).symm
  have hP_eq : P.sum c = P.sum (fun a => |c a|) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    exact (abs_of_nonneg (Finset.mem_filter.mp ha).2).symm
  have hN_eq : N.sum c = - N.sum (fun a => |c a|) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hlt : c a < 0 := lt_of_not_ge (Finset.mem_filter.mp ha).2
    rw [abs_of_neg hlt, neg_neg]
  have hsum_c : s.sum c = P.sum (fun a => |c a|) - N.sum (fun a => |c a|) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun a => 0 ≤ c a) c]
    change P.sum c + N.sum c = _
    rw [hP_eq, hN_eq]
    ring
  have hlhs : s.sum (fun a => |c a|) - |s.sum c| =
      2 * min (P.sum fun a => |c a|) (N.sum fun a => |c a|) := by
    rw [hsum_abs, hsum_c]
    rcases le_total (P.sum fun a => |c a|) (N.sum fun a => |c a|) with hle | hle
    · rw [abs_of_nonpos (by linarith), min_eq_left hle]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right hle]; ring
  rw [hlhs]
  have hpair_ge : 2 * P.sum (fun a => N.sum (fun b => min |c a| |c b|)) ≤
      s.sum (fun a => (s.erase a).sum (fun b => min |c a| |c b|)) := by
    have hsplit : s.sum (fun a => (s.erase a).sum (fun b => min |c a| |c b|)) =
        P.sum (fun a => (s.erase a).sum (fun b => min |c a| |c b|)) +
        N.sum (fun a => (s.erase a).sum (fun b => min |c a| |c b|)) :=
      (Finset.sum_filter_add_sum_filter_not s (fun a => 0 ≤ c a) _).symm
    rw [hsplit]
    have hPN : P.sum (fun a => N.sum (fun b => min |c a| |c b|)) ≤
        P.sum (fun a => (s.erase a).sum (fun b => min |c a| |c b|)) := by
      refine Finset.sum_le_sum fun a ha => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => le_min (abs_nonneg _) (abs_nonneg _))
      intro b hb
      exact Finset.mem_erase.mpr ⟨fun heq => Finset.disjoint_left.mp hdisj ha (heq ▸ hb),
        (Finset.mem_filter.mp hb).1⟩
    have hNP : N.sum (fun b => P.sum (fun a => min |c b| |c a|)) ≤
        N.sum (fun b => (s.erase b).sum (fun a => min |c b| |c a|)) := by
      refine Finset.sum_le_sum fun b hb => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => le_min (abs_nonneg _) (abs_nonneg _))
      intro a ha
      exact Finset.mem_erase.mpr ⟨fun heq => Finset.disjoint_right.mp hdisj hb (heq ▸ ha),
        (Finset.mem_filter.mp ha).1⟩
    have hcomm : N.sum (fun b => P.sum (fun a => min |c b| |c a|)) =
        P.sum (fun a => N.sum (fun b => min |c a| |c b|)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => min_comm _ _
    linarith
  refine le_trans ?_ hpair_ge
  suffices hmin : min (P.sum fun a => |c a|) (N.sum fun a => |c a|) ≤
      P.sum (fun a => N.sum (fun b => min |c a| |c b|)) by linarith
  by_cases hPne : P.Nonempty
  · by_cases hNne : N.Nonempty
    · obtain ⟨a₀, ha₀P, ha₀max⟩ := Finset.exists_max_image P (fun a => |c a|) hPne
      obtain ⟨b₀, hb₀N, hb₀max⟩ := Finset.exists_max_image N (fun b => |c b|) hNne
      rcases le_total |c b₀| |c a₀| with hba | hab
      · calc min (P.sum fun a => |c a|) (N.sum fun a => |c a|)
            ≤ N.sum (fun b => |c b|) := min_le_right _ _
          _ = N.sum (fun b => min |c a₀| |c b|) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              exact (min_eq_right (le_trans (hb₀max b hb) hba)).symm
          _ ≤ P.sum (fun a => N.sum (fun b => min |c a| |c b|)) :=
              Finset.single_le_sum (f := fun a => N.sum (fun b => min |c a| |c b|))
                (fun a _ => Finset.sum_nonneg fun b _ => le_min (abs_nonneg (c a)) (abs_nonneg (c b))) ha₀P
      · calc min (P.sum fun a => |c a|) (N.sum fun a => |c a|)
            ≤ P.sum (fun a => |c a|) := min_le_left _ _
          _ = P.sum (fun a => min |c a| |c b₀|) := by
              refine Finset.sum_congr rfl fun a ha => ?_
              exact (min_eq_left (le_trans (ha₀max a ha) hab)).symm
          _ ≤ P.sum (fun a => N.sum (fun b => min |c a| |c b|)) := by
              refine Finset.sum_le_sum fun a _ => ?_
              exact Finset.single_le_sum (f := fun b => min |c a| |c b|)
                (fun b _ => le_min (abs_nonneg (c a)) (abs_nonneg (c b))) hb₀N
    · rw [Finset.not_nonempty_iff_eq_empty] at hNne
      rw [hNne, Finset.sum_empty]
      have h0 : min (P.sum fun a => |c a|) 0 ≤ 0 := min_le_right _ _
      simp [h0]
  · rw [Finset.not_nonempty_iff_eq_empty] at hPne
    rw [hPne, Finset.sum_empty]
    have h0 : min 0 (N.sum fun a => |c a|) ≤ 0 := min_le_left _ _
    simp [h0]

/-! ### 2. Probabilistic Row Sparsification & Linear Independence -/

private def bernWeight {α : Type*} (p : ℝ) (I J : Finset α) : ℝ :=
  p ^ J.card * (1 - p) ^ (I.card - J.card)

private lemma bernWeight_nonneg {α : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I J : Finset α) : 0 ≤ bernWeight p I J := by
  unfold bernWeight
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

private lemma sum_bernWeight_powerset {α : Type*} [DecidableEq α] (p : ℝ) (I : Finset α) :
    I.powerset.sum (fun J => bernWeight p I J) = 1 := by
  induction I using Finset.induction_on with
  | empty => simp [bernWeight]
  | insert a s ha ih =>
      rw [Finset.powerset_insert]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro J hJ1 hJ2
        rcases Finset.mem_image.mp hJ2 with ⟨J', _, rfl⟩
        exact ha (Finset.mem_powerset.mp hJ1 (Finset.mem_insert_self a J'))
      rw [Finset.sum_union hdisj]
      have h1 : s.powerset.sum (fun J => bernWeight p (insert a s) J) =
          (1 - p) * s.powerset.sum (fun J => bernWeight p s J) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ => ?_
        have hle : J.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hJ)
        unfold bernWeight
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]
        ring
      have h2 : (s.powerset.image (insert a)).sum (fun J => bernWeight p (insert a s) J) =
          p * s.powerset.sum (fun J => bernWeight p s J) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J hJ => ?_
          have haJ : a ∉ J := fun h => ha (Finset.mem_powerset.mp hJ h)
          unfold bernWeight
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haJ,
              Nat.succ_sub_succ_eq_sub, pow_succ]
          ring
        · intro J₁ hJ₁ J₂ hJ₂ heq
          have ha1 : a ∉ J₁ := fun h => ha (Finset.mem_powerset.mp hJ₁ h)
          have ha2 : a ∉ J₂ := fun h => ha (Finset.mem_powerset.mp hJ₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      ring

private lemma sum_bernWeight_mem {α : Type*} [DecidableEq α] (p : ℝ) (I : Finset α)
    {i : α} (hi : i ∈ I) :
    (I.powerset.filter (fun J => i ∈ J)).sum (fun J => bernWeight p I J) = p := by
  have hEq : I.powerset.filter (fun J => i ∈ J) = (I.erase i).powerset.image (insert i) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hsub, hiJ⟩
      refine ⟨J.erase i, ?_, Finset.insert_erase hiJ⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hsub (Finset.mem_erase.mp hx).2⟩
    · rintro ⟨J', hsub, rfl⟩
      refine ⟨?_, Finset.mem_insert_self i J'⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi
      · exact Finset.mem_of_mem_erase (hsub hx')
  rw [hEq, Finset.sum_image]
  · have hstep : (I.erase i).powerset.sum (fun J' => bernWeight p I (insert i J')) =
        p * (I.erase i).powerset.sum (fun J' => bernWeight p (I.erase i) J') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J' hJ' => ?_
      have hiJ' : i ∉ J' := fun h => (Finset.notMem_erase i I) (Finset.mem_powerset.mp hJ' h)
      unfold bernWeight
      have hcardI : I.card = (I.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
      rw [hcardI, Finset.card_insert_of_notMem hiJ', Nat.add_sub_add_right, pow_succ]
      ring
    rw [hstep, sum_bernWeight_powerset, mul_one]
  · intro J₁ hJ₁ J₂ hJ₂ heq
    have hi1 : i ∉ J₁ := fun h => (Finset.notMem_erase i I) (Finset.mem_powerset.mp hJ₁ h)
    have hi2 : i ∉ J₂ := fun h => (Finset.notMem_erase i I) (Finset.mem_powerset.mp hJ₂ h)
    have := congrArg (fun t => t.erase i) heq
    simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this

private lemma sum_bernWeight_mem_two {α : Type*} [DecidableEq α] (p : ℝ) (I : Finset α)
    {i j : α} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    (I.powerset.filter (fun J => i ∈ J ∧ j ∈ J)).sum (fun J => bernWeight p I J) = p ^ 2 := by
  let I' := (I.erase i).erase j
  have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hEq : I.powerset.filter (fun J => i ∈ J ∧ j ∈ J) =
      I'.powerset.image (fun J' => insert i (insert j J')) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hsub, hiJ, hjJ⟩
      refine ⟨(J.erase i).erase j, ?_, ?_⟩
      · intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        exact Finset.mem_erase.mpr ⟨hx1.1, Finset.mem_erase.mpr ⟨hx2.1, hsub hx2.2⟩⟩
      · have hjJi : j ∈ J.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjJ⟩
        rw [Finset.insert_erase hjJi, Finset.insert_erase hiJ]
    · rintro ⟨J', hsub, rfl⟩
      refine ⟨?_, Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hi
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact hj
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hsub hx2))
  rw [hEq, Finset.sum_image]
  · have hstep : I'.powerset.sum (fun J' => bernWeight p I (insert i (insert j J'))) =
        p ^ 2 * I'.powerset.sum (fun J' => bernWeight p I' J') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J' hJ' => ?_
      have hjJ' : j ∉ J' := fun h => (Finset.notMem_erase j (I.erase i)) (Finset.mem_powerset.mp hJ' h)
      have hiJ' : i ∉ J' := fun h =>
        (Finset.notMem_erase i I) (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hJ' h))
      have hi_ins : i ∉ insert j J' := by
        simp [Finset.mem_insert, hij, hiJ']
      have hcardI : I.card = I'.card + 2 := by
        have h1 : I.card = (I.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
        have h2 : (I.erase i).card = I'.card + 1 := (Finset.card_erase_add_one hj').symm
        omega
      unfold bernWeight
      rw [hcardI, Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjJ',
          show J'.card + 1 + 1 = J'.card + 2 by omega, Nat.add_sub_add_right,
          pow_add]
      ring
    rw [hstep, sum_bernWeight_powerset, mul_one]
  · intro J₁ hJ₁ J₂ hJ₂ heq
    have hj1 : j ∉ J₁ := fun h => (Finset.notMem_erase j (I.erase i)) (Finset.mem_powerset.mp hJ₁ h)
    have hj2 : j ∉ J₂ := fun h => (Finset.notMem_erase j (I.erase i)) (Finset.mem_powerset.mp hJ₂ h)
    have hi1 : i ∉ J₁ := fun h =>
      (Finset.notMem_erase i I) (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hJ₁ h))
    have hi2 : i ∉ J₂ := fun h =>
      (Finset.notMem_erase i I) (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hJ₂ h))
    have hi_ins1 : i ∉ insert j J₁ := by simp [Finset.mem_insert, hij, hi1]
    have hi_ins2 : i ∉ insert j J₂ := by simp [Finset.mem_insert, hij, hi2]
    have h1 := congrArg (fun t => (t.erase i).erase j) heq
    simpa [Finset.erase_insert hi_ins1, Finset.erase_insert hi_ins2,
           Finset.erase_insert hj1, Finset.erase_insert hj2] using h1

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
      LinearIndependent ℝ (fun i : J₂ => fun v : rows => W v i.val) := by
  have _ := hk
  let I₀ := earlySet.filter fun i => B / 2 ≤ rows.sum fun v => |V v i|
  let p := p_early t
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hp_pos : 0 < p := by
    change 0 < 1 / (4 * (t : ℝ))
    positivity
  have hp_le_one : p ≤ 1 := by
    change 1 / (4 * (t : ℝ)) ≤ 1
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hI0_sub : I₀ ⊆ earlySet := Finset.filter_subset _ _
  -- For each i ∈ I₀ and J ⊆ I₀, define shared and unshared ℓ¹ mass of V_i
  let unshared : ColIdx → Finset ColIdx → ℝ := fun i J =>
    (rows.filter fun v => ∀ j ∈ J, j ≠ i → V v j = 0).sum fun v => |V v i|
  let shared : ColIdx → Finset ColIdx → ℝ := fun i J =>
    (rows.filter fun v => ¬ (∀ j ∈ J, j ≠ i → V v j = 0)).sum fun v => |V v i|
  have hunsh_add : ∀ i J, unshared i J + shared i J = rows.sum (fun v => |V v i|) :=
    fun i J => Finset.sum_filter_add_sum_filter_not rows _ _
  -- Step 3a: For each i ∈ I₀, E[1_{i ∈ J} * shared(i, J)] ≤ (1/2) * p * ‖V_i‖₁
  have hshared_exp : ∀ i ∈ I₀,
      (I₀.powerset.filter fun J => i ∈ J).sum (fun J => bernWeight p I₀ J * shared i J) ≤
        (1 / 2 : ℝ) * p * rows.sum (fun v => |V v i|) := by
    intro i hi
    have hpoint : ∀ J ∈ I₀.powerset.filter (fun J => i ∈ J),
        shared i J ≤ rows.sum (fun v =>
          |V v i| * ((I₀.erase i).filter (fun j => V v j ≠ 0)).sum
            (fun j => if j ∈ J then (1 : ℝ) else 0)) := by
      intro J hJmem
      dsimp only [shared]
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs with hsh
      · exact mul_nonneg (abs_nonneg (V v i))
          (Finset.sum_nonneg (f := fun j => if j ∈ J then (1 : ℝ) else 0)
            fun _ _ => by split_ifs <;> norm_num)
      · have hsh' : ∃ j ∈ J, j ≠ i ∧ V v j ≠ 0 := by
          by_contra hnone
          apply hsh
          intro j hj hji
          by_contra hne
          exact hnone ⟨j, hj, hji, hne⟩
        rcases hsh' with ⟨j, hjJ, hji, hVvj⟩
        have hjI0 : j ∈ I₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJmem).1 hjJ
        have hj_mem : j ∈ (I₀.erase i).filter (fun j => V v j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, hjI0⟩, hVvj⟩
        have hone : (1 : ℝ) ≤ ((I₀.erase i).filter (fun j => V v j ≠ 0)).sum
            (fun j => if j ∈ J then (1 : ℝ) else 0) := by
          calc (1 : ℝ) = (if j ∈ J then (1 : ℝ) else 0) := by simp [hjJ]
            _ ≤ _ := Finset.single_le_sum (f := fun j => if j ∈ J then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hj_mem
        calc |V v i| = |V v i| * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hone (abs_nonneg _)
    have h1 : (I₀.powerset.filter fun J => i ∈ J).sum (fun J => bernWeight p I₀ J * shared i J) ≤
        rows.sum (fun v => |V v i| *
          (((I₀.erase i).filter (fun j => V v j ≠ 0)).card : ℝ) * p ^ 2) := by
      calc (I₀.powerset.filter fun J => i ∈ J).sum (fun J => bernWeight p I₀ J * shared i J)
          ≤ (I₀.powerset.filter fun J => i ∈ J).sum (fun J => bernWeight p I₀ J *
              rows.sum (fun v => |V v i| * ((I₀.erase i).filter (fun j => V v j ≠ 0)).sum
                (fun j => if j ∈ J then (1 : ℝ) else 0))) := by
            refine Finset.sum_le_sum fun J hJ =>
              mul_le_mul_of_nonneg_left (hpoint J hJ) (bernWeight_nonneg (le_of_lt hp_pos) hp_le_one I₀ J)
        _ = rows.sum (fun v => |V v i| *
              ((I₀.erase i).filter (fun j => V v j ≠ 0)).sum (fun j =>
                (I₀.powerset.filter fun J => i ∈ J).sum (fun J =>
                  if j ∈ J then bernWeight p I₀ J else 0))) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun J _ => ?_
            split_ifs <;> ring
        _ = rows.sum (fun v => |V v i| *
              (((I₀.erase i).filter (fun j => V v j ≠ 0)).card : ℝ) * p ^ 2) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hinner : ((I₀.erase i).filter (fun j => V v j ≠ 0)).sum (fun j =>
                (I₀.powerset.filter fun J => i ∈ J).sum (fun J =>
                  if j ∈ J then bernWeight p I₀ J else 0)) =
                (((I₀.erase i).filter (fun j => V v j ≠ 0)).card : ℝ) * p ^ 2 := by
              have hterm : ∀ j ∈ (I₀.erase i).filter (fun j => V v j ≠ 0),
                  (I₀.powerset.filter fun J => i ∈ J).sum (fun J =>
                    if j ∈ J then bernWeight p I₀ J else 0) = p ^ 2 := by
                intro j hj
                have hj' := Finset.mem_erase.mp (Finset.mem_filter.mp hj).1
                rw [← Finset.sum_filter, Finset.filter_filter]
                exact sum_bernWeight_mem_two p I₀ hi hj'.2 (Ne.symm hj'.1)
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
            rw [hinner, mul_assoc]
    refine le_trans h1 ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    by_cases hV0 : V v i = 0
    · simp [hV0]
    · have hcard : ((I₀.erase i).filter (fun j => V v j ≠ 0)).card ≤ 2 * t - 1 := by
        have hsub : (I₀.erase i).filter (fun j => V v j ≠ 0) ⊆
            (earlySet.filter (fun j => V v j ≠ 0)).erase i := by
          intro j hj
          have hj1 := Finset.mem_filter.mp hj
          have hj2 := Finset.mem_erase.mp hj1.1
          exact Finset.mem_erase.mpr ⟨hj2.1, Finset.mem_filter.mpr ⟨hI0_sub hj2.2, hj1.2⟩⟩
        have himem : i ∈ earlySet.filter (fun j => V v j ≠ 0) :=
          Finset.mem_filter.mpr ⟨hI0_sub hi, hV0⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem himem] at hle
        have hbound := hrow_supp v hv
        omega
      have hcard_r : (((I₀.erase i).filter (fun j => V v j ≠ 0)).card : ℝ) ≤ 2 * (t : ℝ) := by
        have : ((I₀.erase i).filter (fun j => V v j ≠ 0)).card ≤ 2 * t := by omega
        exact_mod_cast this
      have h2tp : (2 * (t : ℝ)) * p = 1 / 2 := by
        change (2 * (t : ℝ)) * (1 / (4 * (t : ℝ))) = 1 / 2
        field_simp [ne_of_gt ht_pos]
        ring
      have hmul : (((I₀.erase i).filter (fun j => V v j ≠ 0)).card : ℝ) * p ^ 2 ≤ (1 / 2 : ℝ) * p := by
        calc (((I₀.erase i).filter (fun j => V v j ≠ 0)).card : ℝ) * p ^ 2
            ≤ (2 * (t : ℝ)) * p ^ 2 := mul_le_mul_of_nonneg_right hcard_r (sq_nonneg p)
          _ = ((2 * (t : ℝ)) * p) * p := by ring
          _ = (1 / 2 : ℝ) * p := by rw [h2tp]
      calc |V v i| * (((I₀.erase i).filter (fun j => V v j ≠ 0)).card : ℝ) * p ^ 2
          = |V v i| * ((((I₀.erase i).filter (fun j => V v j ≠ 0)).card : ℝ) * p ^ 2) := by ring
        _ ≤ |V v i| * ((1 / 2 : ℝ) * p) := mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
        _ = (1 / 2 : ℝ) * p * |V v i| := by ring
  -- Step 3b: Markov per column i ∈ I₀: Pr[i ∈ J ∧ B/8 ≤ unshared(i, J)] ≥ p / 3
  have hgood_prob : ∀ i ∈ I₀,
      p / 3 ≤ (I₀.powerset.filter fun J => i ∈ J ∧ B / 8 ≤ unshared i J).sum
        (fun J => bernWeight p I₀ J) := by
    intro i hi
    let normVi := rows.sum fun v => |V v i|
    have hnormVi : B / 2 ≤ normVi := (Finset.mem_filter.mp hi).2
    have hnormVi_pos : 0 < normVi := by linarith
    let BadJ := I₀.powerset.filter fun J => i ∈ J ∧ ¬ (B / 8 ≤ unshared i J)
    let GoodJ := I₀.powerset.filter fun J => i ∈ J ∧ B / 8 ≤ unshared i J
    have hsum_split :
        GoodJ.sum (fun J => bernWeight p I₀ J) + BadJ.sum (fun J => bernWeight p I₀ J) = p := by
      have h1 : GoodJ.sum (fun J => bernWeight p I₀ J) + BadJ.sum (fun J => bernWeight p I₀ J) =
          (I₀.powerset.filter fun J => i ∈ J).sum (fun J => bernWeight p I₀ J) := by
        have hG : GoodJ = (I₀.powerset.filter fun J => i ∈ J).filter (fun J => B / 8 ≤ unshared i J) := by
          ext J; simp [GoodJ, Finset.mem_filter, and_assoc]
        have hB' : BadJ = (I₀.powerset.filter fun J => i ∈ J).filter (fun J => ¬ (B / 8 ≤ unshared i J)) := by
          ext J; simp [BadJ, Finset.mem_filter, and_assoc]
        rw [hG, hB']
        exact Finset.sum_filter_add_sum_filter_not _ _ _
      rw [h1, sum_bernWeight_mem p I₀ hi]
    have hmarkov : (3 / 4 : ℝ) * normVi * BadJ.sum (fun J => bernWeight p I₀ J) ≤
        (1 / 2 : ℝ) * p * normVi := by
      calc (3 / 4 : ℝ) * normVi * BadJ.sum (fun J => bernWeight p I₀ J)
          = BadJ.sum (fun J => bernWeight p I₀ J * ((3 / 4 : ℝ) * normVi)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by ring
        _ ≤ BadJ.sum (fun J => bernWeight p I₀ J * shared i J) := by
            refine Finset.sum_le_sum fun J hJ => ?_
            have hlt : unshared i J < B / 8 := lt_of_not_ge (Finset.mem_filter.mp hJ).2.2
            have hsh_ge : (3 / 4 : ℝ) * normVi ≤ shared i J := by
              have := hunsh_add i J
              change unshared i J + shared i J = normVi at this
              linarith
            exact mul_le_mul_of_nonneg_left hsh_ge (bernWeight_nonneg (le_of_lt hp_pos) hp_le_one I₀ J)
        _ ≤ (I₀.powerset.filter fun J => i ∈ J).sum (fun J => bernWeight p I₀ J * shared i J) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun J _ _ =>
              mul_nonneg (bernWeight_nonneg (le_of_lt hp_pos) hp_le_one I₀ J)
                (Finset.sum_nonneg fun _ _ => abs_nonneg _))
            intro J hJ
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hJ).1, (Finset.mem_filter.mp hJ).2.1⟩
        _ ≤ (1 / 2 : ℝ) * p * normVi := hshared_exp i hi
    have hbad_le : BadJ.sum (fun J => bernWeight p I₀ J) ≤ (2 / 3 : ℝ) * p := by
      nlinarith
    linarith
  -- Step 3c: Averaging gives a deterministic J ⊆ I₀ with |J₁| ≥ p * k / 4
  let J1Of : Finset ColIdx → Finset ColIdx := fun J => J.filter fun i => B / 8 ≤ unshared i J
  have hexp_J1 : (I₀.card : ℝ) * (p / 3) ≤
      I₀.powerset.sum (fun J => bernWeight p I₀ J * (J1Of J).card) := by
    have hswap : I₀.powerset.sum (fun J => bernWeight p I₀ J * (J1Of J).card) =
        I₀.sum (fun i => (I₀.powerset.filter fun J => i ∈ J ∧ B / 8 ≤ unshared i J).sum
          (fun J => bernWeight p I₀ J)) := by
      have hcard_eq : ∀ J ∈ I₀.powerset,
          ((J1Of J).card : ℝ) = I₀.sum (fun i => if i ∈ J ∧ B / 8 ≤ unshared i J then (1 : ℝ) else 0) := by
        intro J hJ
        have hEq : J1Of J = I₀.filter (fun i => i ∈ J ∧ B / 8 ≤ unshared i J) := by
          ext i
          simp only [J1Of, Finset.mem_filter]
          constructor
          · rintro ⟨hiJ, hge⟩; exact ⟨Finset.mem_powerset.mp hJ hiJ, hiJ, hge⟩
          · rintro ⟨_, hiJ, hge⟩; exact ⟨hiJ, hge⟩
        rw [hEq, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      calc I₀.powerset.sum (fun J => bernWeight p I₀ J * (J1Of J).card)
          = I₀.powerset.sum (fun J => bernWeight p I₀ J *
              I₀.sum (fun i => if i ∈ J ∧ B / 8 ≤ unshared i J then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun J hJ => by rw [hcard_eq J hJ]
        _ = I₀.sum (fun i => I₀.powerset.sum (fun J =>
              if i ∈ J ∧ B / 8 ≤ unshared i J then bernWeight p I₀ J else 0)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => ?_
            split_ifs <;> ring
        _ = _ := Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
    rw [hswap]
    calc (I₀.card : ℝ) * (p / 3)
        = I₀.sum (fun _ => p / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hgood_prob
  have hexists_J : ∃ J ∈ I₀.powerset, (I₀.card : ℝ) * (p / 3) ≤ ((J1Of J).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : I₀.powerset.sum (fun J => bernWeight p I₀ J * (J1Of J).card) <
        I₀.powerset.sum (fun J => bernWeight p I₀ J * ((I₀.card : ℝ) * (p / 3))) := by
      refine Finset.sum_lt_sum ?_ ?_
      · intro J hJ
        exact mul_le_mul_of_nonneg_left (le_of_lt (hno J hJ))
          (bernWeight_nonneg (le_of_lt hp_pos) hp_le_one I₀ J)
      · refine ⟨∅, Finset.empty_mem_powerset I₀, ?_⟩
        have hpos : 0 < bernWeight p I₀ ∅ := by
          unfold bernWeight
          have h1mp : 0 < 1 - p := by
            change 0 < 1 - 1 / (4 * (t : ℝ))
            have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
            have : 1 / (4 * (t : ℝ)) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            linarith
          positivity
        exact mul_lt_mul_of_pos_left (hno ∅ (Finset.empty_mem_powerset I₀)) hpos
    rw [← Finset.sum_mul, sum_bernWeight_powerset, one_mul] at hlt
    linarith
  rcases hexists_J with ⟨J, hJ_pow, hJ1_card⟩
  have hJ_sub_I0 : J ⊆ I₀ := Finset.mem_powerset.mp hJ_pow
  let J₁ := J1Of J
  have hJ1_ge : p * (earlySet.card : ℝ) / 4 ≤ (J₁.card : ℝ) := by
    have hI0_r : 3 * (earlySet.card : ℝ) ≤ (I₀.card : ℝ) * 4 := by exact_mod_cast hI0
    nlinarith
  -- Step 3d: Trim columns with ‖W_i - V_i‖₁ ≥ B / 16
  let J₂ := J₁.filter fun i => rows.sum (fun v => |W v i - V v i|) < B / 16
  let BadTrim := earlySet.filter fun i => B / 16 ≤ rows.sum (fun v => |W v i - V v i|)
  have hBadTrim_le : (BadTrim.card : ℝ) ≤ p * (earlySet.card : ℝ) / 8 := by
    have h1 : (BadTrim.card : ℝ) * (B / 16) ≤
        BadTrim.sum (fun i => rows.sum fun v => |W v i - V v i|) := by
      calc (BadTrim.card : ℝ) * (B / 16)
          = BadTrim.sum (fun _ => B / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    have h2 : BadTrim.sum (fun i => rows.sum fun v => |W v i - V v i|) ≤
        2 * (t : ℝ) * (earlySet.card : ℝ) * delta_early t * B :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => Finset.sum_nonneg fun v _ => abs_nonneg _)) hW_V
    have hdelta : 2 * (t : ℝ) * delta_early t = p / 5000 := by
      change 2 * (t : ℝ) * (p / (10000 * (t : ℝ))) = p / 5000
      field_simp [ne_of_gt ht_pos]
      ring
    have h3 : (BadTrim.card : ℝ) * (B / 16) ≤ (p * (earlySet.card : ℝ) / 5000) * B := by
      calc (BadTrim.card : ℝ) * (B / 16)
          ≤ 2 * (t : ℝ) * (earlySet.card : ℝ) * delta_early t * B := le_trans h1 h2
        _ = (2 * (t : ℝ) * delta_early t) * (earlySet.card : ℝ) * B := by ring
        _ = (p * (earlySet.card : ℝ) / 5000) * B := by rw [hdelta]; ring
    have h4 : (BadTrim.card : ℝ) ≤ p * (earlySet.card : ℝ) * 16 / 5000 := by nlinarith
    have hk_nn : (0 : ℝ) ≤ (earlySet.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hJ2_sub_early : J₂ ⊆ earlySet :=
    Finset.Subset.trans (Finset.filter_subset _ _)
      (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.Subset.trans hJ_sub_I0 hI0_sub))
  have hJ2_card : p * (earlySet.card : ℝ) / 8 ≤ (J₂.card : ℝ) := by
    have hsub : J₁ ⊆ J₂ ∪ BadTrim := by
      intro i hi
      by_cases hlt : rows.sum (fun v => |W v i - V v i|) < B / 16
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hlt⟩)
      · have hi_early : i ∈ earlySet :=
          hI0_sub (hJ_sub_I0 (Finset.filter_subset _ _ hi))
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi_early, le_of_not_gt hlt⟩)
    have hcle : J₁.card ≤ J₂.card + BadTrim.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le J₂ BadTrim)
    have hcle_r : (J₁.card : ℝ) ≤ (J₂.card : ℝ) + (BadTrim.card : ℝ) := by exact_mod_cast hcle
    linarith
  -- Step 3e: ℓ¹ diagonal dominance on disjoint unshared rows gives ℝ-linear independence
  refine ⟨J₂, hJ2_sub_early, hJ2_card, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨i₀, hi₀⟩
  let R_of : ColIdx → Finset RowIdx := fun i =>
    rows.filter fun v => V v i ≠ 0 ∧ ∀ j ∈ J, j ≠ i → V v j = 0
  have hR_sub : ∀ i, R_of i ⊆ rows := fun i => Finset.filter_subset _ _
  have hR_disj : ∀ i₁ ∈ J₂, ∀ i₂ ∈ J₂, i₁ ≠ i₂ → Disjoint (R_of i₁) (R_of i₂) := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hi₂J : i₂ ∈ J := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).1
    have hzero := (Finset.mem_filter.mp hv1).2.2 i₂ hi₂J hne.symm
    exact (Finset.mem_filter.mp hv2).2.1 hzero
  have hR_mass : ∀ i ∈ J₂, B / 8 ≤ (R_of i).sum (fun v => |V v i|) := by
    intro i hi
    have hge : B / 8 ≤ unshared i J := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have heq : (R_of i).sum (fun v => |V v i|) = unshared i J := by
      dsimp only [R_of, unshared]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hV : V v i = 0
      · simp [hV]
      · simp [hV]
    rw [heq]; exact hge
  -- Pointwise on v ∈ R_of i: |c i| * |V v i| ≤ ∑_j |c j| * |W v j - V v j|
  have hpt : ∀ (i : J₂) (v : RowIdx), v ∈ R_of i.val →
      |c i| * |V v i.val| ≤ Finset.univ.sum (fun j : J₂ => |c j| * |W v j.val - V v j.val|) := by
    intro i v hv
    have hv_rows : v ∈ rows := (Finset.mem_filter.mp hv).1
    have hrow0 : Finset.univ.sum (fun j : J₂ => c j * W v j.val) = 0 := by
      have := congrFun hc ⟨v, hv_rows⟩
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hVsum : Finset.univ.sum (fun j : J₂ => c j * V v j.val) = c i * V v i.val := by
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        have hjJ : j.val ∈ J := (Finset.mem_filter.mp (Finset.mem_filter.mp j.2).1).1
        have hne : j.val ≠ i.val := fun h => hji (Subtype.ext h)
        rw [(Finset.mem_filter.mp hv).2.2 j.val hjJ hne, mul_zero]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    have hEq : c i * V v i.val =
        - Finset.univ.sum (fun j : J₂ => c j * (W v j.val - V v j.val)) := by
      have : Finset.univ.sum (fun j : J₂ => c j * (W v j.val - V v j.val)) =
          Finset.univ.sum (fun j : J₂ => c j * W v j.val) -
          Finset.univ.sum (fun j : J₂ => c j * V v j.val) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hrow0, hVsum]; ring
    calc |c i| * |V v i.val| = |c i * V v i.val| := (abs_mul _ _).symm
      _ = |Finset.univ.sum (fun j : J₂ => c j * (W v j.val - V v j.val))| := by
          rw [hEq, abs_neg]
      _ ≤ Finset.univ.sum (fun j : J₂ => |c j * (W v j.val - V v j.val)|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_congr rfl fun j _ => abs_mul _ _
  -- Sum over v ∈ R_of i and i : J₂
  have hLHS : (B / 8) * Finset.univ.sum (fun i : J₂ => |c i|) ≤
      Finset.univ.sum (fun i : J₂ => (R_of i.val).sum (fun v => |c i| * |V v i.val|)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_left (hR_mass i.val i.2) (abs_nonneg _)
  have hMID : Finset.univ.sum (fun i : J₂ => (R_of i.val).sum (fun v => |c i| * |V v i.val|)) ≤
      Finset.univ.sum (fun j : J₂ => |c j| * rows.sum (fun v => |W v j.val - V v j.val|)) := by
    calc Finset.univ.sum (fun i : J₂ => (R_of i.val).sum (fun v => |c i| * |V v i.val|))
        ≤ Finset.univ.sum (fun i : J₂ => (R_of i.val).sum (fun v =>
            Finset.univ.sum (fun j : J₂ => |c j| * |W v j.val - V v j.val|))) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v hv => hpt i v hv
      _ = Finset.univ.sum (fun j : J₂ => |c j| *
            Finset.univ.sum (fun i : J₂ => (R_of i.val).sum (fun v => |W v j.val - V v j.val|))) := by
          trans (Finset.univ.sum fun i : J₂ => Finset.univ.sum fun j : J₂ =>
              (R_of i.val).sum fun v => |c j| * |W v j.val - V v j.val|)
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ Finset.univ.sum (fun j : J₂ => |c j| * rows.sum (fun v => |W v j.val - V v j.val|)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset J₂)) (fun i : J₂ => R_of i.val) := by
            intro i₁ _ i₂ _ hne
            exact hR_disj i₁.val i₁.2 i₂.val i₂.2 (fun h => hne (Subtype.ext h))
          rw [← Finset.sum_biUnion hpw]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
          exact hR_sub i.val hvi
  have hRHS : Finset.univ.sum (fun j : J₂ => |c j| * rows.sum (fun v => |W v j.val - V v j.val|)) <
      (B / 16) * Finset.univ.sum (fun j : J₂ => |c j|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum ?_ ?_
    · intro j _
      have hlt : rows.sum (fun v => |W v j.val - V v j.val|) < B / 16 := (Finset.mem_filter.mp j.2).2
      rw [mul_comm (B / 16)]
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (abs_nonneg _)
    · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      have hlt : rows.sum (fun v => |W v i₀.val - V v i₀.val|) < B / 16 := (Finset.mem_filter.mp i₀.2).2
      rw [mul_comm (B / 16)]
      exact mul_lt_mul_of_pos_left hlt (abs_pos.mpr hi₀)
  have hsum_pos : 0 < Finset.univ.sum (fun i : J₂ => |c i|) :=
    lt_of_lt_of_le (abs_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_univ i₀))
  nlinarith

/-! ### 3. Upper-Triangular Valuation Minor Rank Lemma -/

theorem lem_upper_triangular_rank {L : ℕ} (M : Fin L → Fin L → ℝ)
    (hdiag : ∀ a : Fin L, M a a ≠ 0)
    (hupper : ∀ a b : Fin L, b < a → M a b = 0) :
    LinearIndependent ℝ (fun b : Fin L => fun a : Fin L => M a b) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  let S := Finset.univ.filter fun b : Fin L => c b ≠ 0
  have hSne : S.Nonempty := by
    rcases hnot with ⟨b, hb⟩
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  let a := S.max' hSne
  have haS : a ∈ S := Finset.max'_mem S hSne
  have hca : c a ≠ 0 := (Finset.mem_filter.mp haS).2
  have hrow : Finset.univ.sum (fun b : Fin L => c b * M a b) = 0 := by
    have := congrFun hc a
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hsingle : Finset.univ.sum (fun b : Fin L => c b * M a b) = c a * M a a := by
    rw [Finset.sum_eq_single a]
    · intro b _ hba
      rcases lt_or_gt_of_ne hba with hlt | hgt
      · rw [hupper a b hlt, mul_zero]
      · have hbnot : b ∉ S := fun hbS => not_lt_of_ge (Finset.le_max' S b hbS) hgt
        have hcb : c b = 0 := by
          by_contra hne
          exact hbnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne⟩)
        rw [hcb, zero_mul]
    · intro ha'; exact (ha' (Finset.mem_univ a)).elim
  rw [hsingle] at hrow
  exact (mul_ne_zero hca (hdiag a)) hrow

/-! ### 4. Multivariate Polynomial Grid Non-Vanishing -/

private lemma mvpoly_eval_grid_nonvanishing {E : Type*} [Field E] [DecidableEq E] :
    ∀ {m Δ : ℕ} (Q : MvPolynomial (Fin m) E), Q ≠ 0 → Q.totalDegree ≤ Δ →
      ∀ (X : Finset E), Δ < X.card →
        ∃ t : Fin m → E, (∀ j, t j ∈ X) ∧ MvPolynomial.eval t Q ≠ 0
  | 0, Δ, Q, hQ, _, X, _ => by
      refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
      intro hev
      apply hQ
      have hC : Q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 Q) := by
        ext s
        have hs0 : s = 0 := Finsupp.ext fun j => j.elim0
        subst hs0
        simp only [MvPolynomial.coeff_C, ↓reduceIte]
        have : MvPolynomial.eval Fin.elim0 Q = Q.coeff 0 := by
          rw [MvPolynomial.eval_eq']
          rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb0
            exfalso; apply hb0; exact Finsupp.ext fun j => j.elim0
          · intro h0
            simp [MvPolynomial.notMem_support_iff.mp h0]
        exact this.symm
      rw [hC, hev, map_zero]
  | m + 1, Δ, Q, hQ, hdeg, X, hX => by
      let R : Polynomial (MvPolynomial (Fin m) E) := MvPolynomial.finSuccEquiv E m Q
      have hR : R ≠ 0 := by
        intro h0
        apply hQ
        exact (MvPolynomial.finSuccEquiv E m).injective (by simpa [R] using h0)
      let k := R.natDegree
      let c : MvPolynomial (Fin m) E := R.coeff k
      have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR
      have hcoeff_eq : ∀ s' : Fin m →₀ ℕ,
          c.coeff s' = Q.coeff (Finsupp.cons k s') := fun s' => by
        simp [c, R, MvPolynomial.finSuccEquiv_coeff_coeff]
      have hk_le : k ≤ Δ := by
        obtain ⟨s', hs'⟩ : ∃ s' : Fin m →₀ ℕ, c.coeff s' ≠ 0 := by
          by_contra h0
          push Not at h0
          apply hc; ext s'; exact h0 s'
        have hQmem : Finsupp.cons k s' ∈ Q.support := by
          rw [MvPolynomial.mem_support_iff, ← hcoeff_eq]; exact hs'
        have hsum : (Finsupp.cons k s').sum (fun _ e => e) ≤ Q.totalDegree :=
          MvPolynomial.le_totalDegree hQmem
        have hk_sum : k ≤ (Finsupp.cons k s').sum (fun _ e => e) := by
          rw [Finsupp.sum_cons]
          omega
        omega
      have hc_deg : c.totalDegree ≤ Δ := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun s' hs' => ?_
        have hQmem : Finsupp.cons k s' ∈ Q.support := by
          rw [MvPolynomial.mem_support_iff, ← hcoeff_eq]
          exact MvPolynomial.mem_support_iff.mp hs'
        have hsum : (Finsupp.cons k s').sum (fun _ e => e) ≤ Q.totalDegree :=
          MvPolynomial.le_totalDegree hQmem
        have hs'_le : s'.sum (fun _ e => e) ≤ (Finsupp.cons k s').sum (fun _ e => e) := by
          rw [Finsupp.sum_cons]
          omega
        omega
      obtain ⟨t', ht'X, hct'⟩ := mvpoly_eval_grid_nonvanishing c hc hc_deg X hX
      let f : Polynomial E := R.map (MvPolynomial.eval t')
      have hfk : f.coeff k ≠ 0 := by
        rw [Polynomial.coeff_map]
        exact hct'
      have hf : f ≠ 0 := fun h0 => hfk (by simp [h0])
      have hf_deg : f.natDegree ≤ Δ := le_trans Polynomial.natDegree_map_le hk_le
      have hroots : f.roots.toFinset.card ≤ Δ :=
        le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' f) hf_deg)
      have hne_sub : ¬ X ⊆ f.roots.toFinset := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨x₀, hx₀X, hx₀not⟩ := Finset.not_subset.mp hne_sub
      have hfx₀ : f.eval x₀ ≠ 0 := by
        intro h0
        apply hx₀not
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
        exact h0
      refine ⟨Fin.cons x₀ t', ?_, ?_⟩
      · intro j
        refine Fin.cases hx₀X ht'X j
      · have hev : MvPolynomial.eval (Fin.cons x₀ t') Q = f.eval x₀ := by
          dsimp only [f, R]
          rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map]
        rw [hev]
        exact hfx₀

theorem lem_mvpoly_grid_nonvanishing {E : Type*} [Field E] [CharZero E] [DecidableEq E]
    {m Δ : ℕ} (P : MvPolynomial (Fin m) ℚ) (hP : P ≠ 0) (hdeg : P.totalDegree ≤ Δ)
    (X : Finset E) (hX : Δ < X.card) :
    ∃ t : Fin m → E, (∀ j, t j ∈ X) ∧ MvPolynomial.aeval t P ≠ 0 := by
  let Q : MvPolynomial (Fin m) E := MvPolynomial.map (algebraMap ℚ E) P
  have hQ : Q ≠ 0 := by
    intro h0
    apply hP
    exact MvPolynomial.map_injective (algebraMap ℚ E) (RingHom.injective _)
      (by simpa [Q] using h0)
  have hQdeg : Q.totalDegree ≤ Δ :=
    le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) hdeg
  obtain ⟨t, htX, htQ⟩ := mvpoly_eval_grid_nonvanishing Q hQ hQdeg X hX
  refine ⟨t, htX, ?_⟩
  have heq : MvPolynomial.aeval t P = MvPolynomial.eval t Q := by
    dsimp only [Q]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]
  rw [heq]
  exact htQ

/-! ### 5. Infinite-Order Möbius Transformations (Lemma 6.5) -/

private lemma det_ne_zero_gl2 {K : Type*} [Field K] (g : Matrix.GeneralLinearGroup (Fin 2) K) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 ≠ 0 := by
  have hdet : g.val.det ≠ 0 := Units.ne_zero (Matrix.GeneralLinearGroup.det g)
  simpa [Matrix.det_fin_two] using hdet

private lemma mobiusAct_one {K : Type*} [Field K] [DecidableEq K] (x : P1 K) :
    mobiusAct (1 : Matrix.GeneralLinearGroup (Fin 2) K) x = x := by
  cases x with
  | inl z => simp [mobiusAct]
  | inr u => cases u; simp [mobiusAct]

private lemma mobiusAct_mul {K : Type*} [Field K] [DecidableEq K]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 2) K) (x : P1 K) :
    mobiusAct (g₁ * g₂) x = mobiusAct g₁ (mobiusAct g₂ x) := by
  have hdet1 := det_ne_zero_gl2 g₁
  have hdet2 := det_ne_zero_gl2 g₂
  have hm00 : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 + g₁.val 0 1 * g₂.val 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm01 : (g₁ * g₂).val 0 1 = g₁.val 0 0 * g₂.val 0 1 + g₁.val 0 1 * g₂.val 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm10 : (g₁ * g₂).val 1 0 = g₁.val 1 0 * g₂.val 0 0 + g₁.val 1 1 * g₂.val 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm11 : (g₁ * g₂).val 1 1 = g₁.val 1 0 * g₂.val 0 1 + g₁.val 1 1 * g₂.val 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  cases x with
  | inr u =>
      cases u
      simp only [mobiusAct, hm00, hm10]
      set a₁ := g₁.val 0 0; set b₁ := g₁.val 0 1; set c₁ := g₁.val 1 0; set d₁ := g₁.val 1 1
      set a₂ := g₂.val 0 0; set b₂ := g₂.val 0 1; set c₂ := g₂.val 1 0; set d₂ := g₂.val 1 1
      by_cases hc2 : c₂ = 0
      · have ha2 : a₂ ≠ 0 := by intro h; apply hdet2; rw [h, hc2]; ring
        simp only [hc2, mul_zero, add_zero, ↓reduceIte]
        by_cases hc1 : c₁ = 0
        · simp [hc1]
        · have hne : c₁ * a₂ ≠ 0 := mul_ne_zero hc1 ha2
          simp only [hne, hc1, ↓reduceIte]
          congr 1; field_simp [ha2, hc1]
      · simp only [hc2, ↓reduceIte]
        have hden : c₁ * (a₂ / c₂) + d₁ = (c₁ * a₂ + d₁ * c₂) / c₂ := by field_simp [hc2]
        simp only [hden, div_eq_zero_iff]
        by_cases hsum : c₁ * a₂ + d₁ * c₂ = 0
        · simp [hsum]
        · simp only [hsum, hc2, or_self, ↓reduceIte]
          congr 1
          field_simp [hc2, hsum]
  | inl z =>
      simp only [mobiusAct, hm00, hm01, hm10, hm11]
      set a₁ := g₁.val 0 0; set b₁ := g₁.val 0 1; set c₁ := g₁.val 1 0; set d₁ := g₁.val 1 1
      set a₂ := g₂.val 0 0; set b₂ := g₂.val 0 1; set c₂ := g₂.val 1 0; set d₂ := g₂.val 1 1
      have hden_eq : (c₁ * a₂ + d₁ * c₂) * z + (c₁ * b₂ + d₁ * d₂) =
          c₁ * (a₂ * z + b₂) + d₁ * (c₂ * z + d₂) := by ring
      have hnum_eq : (a₁ * a₂ + b₁ * c₂) * z + (a₁ * b₂ + b₁ * d₂) =
          a₁ * (a₂ * z + b₂) + b₁ * (c₂ * z + d₂) := by ring
      rw [hden_eq, hnum_eq]
      by_cases hd2 : c₂ * z + d₂ = 0
      · have hnum2 : a₂ * z + b₂ ≠ 0 := by
          intro h0
          apply hdet2
          linear_combination a₂ * hd2 - c₂ * h0
        simp only [hd2, mul_zero, add_zero, ↓reduceIte]
        by_cases hc1 : c₁ = 0
        · simp [hc1]
        · have hne : c₁ * (a₂ * z + b₂) ≠ 0 := mul_ne_zero hc1 hnum2
          simp only [hne, hc1, ↓reduceIte]
          congr 1; field_simp [hnum2, hc1]
      · simp only [hd2, ↓reduceIte]
        have hden : c₁ * ((a₂ * z + b₂) / (c₂ * z + d₂)) + d₁ =
            (c₁ * (a₂ * z + b₂) + d₁ * (c₂ * z + d₂)) / (c₂ * z + d₂) := by
          rw [mul_div_assoc', div_add' _ _ _ hd2]
        simp only [hden, div_eq_zero_iff]
        by_cases hsum : c₁ * (a₂ * z + b₂) + d₁ * (c₂ * z + d₂) = 0
        · simp [hsum]
        · simp only [hsum, hd2, or_self, ↓reduceIte]
          congr 1
          have hnum : a₁ * ((a₂ * z + b₂) / (c₂ * z + d₂)) + b₁ =
              (a₁ * (a₂ * z + b₂) + b₁ * (c₂ * z + d₂)) / (c₂ * z + d₂) := by
            rw [mul_div_assoc', div_add' _ _ _ hd2]
          rw [hnum, div_div_div_cancel_right₀ hd2]

private lemma mobiusAct_pow {K : Type*} [Field K] [DecidableEq K]
    (g : Matrix.GeneralLinearGroup (Fin 2) K) (n : ℕ) (x : P1 K) :
    (mobiusAct g)^[n] x = mobiusAct (g ^ n) x := by
  induction n generalizing x with
  | zero => simp [mobiusAct_one]
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih, ← mobiusAct_mul, ← pow_succ]

private lemma mobiusAct_injective {K : Type*} [Field K] [DecidableEq K]
    (g : Matrix.GeneralLinearGroup (Fin 2) K) :
    Function.Injective (mobiusAct g) := by
  intro x y hxy
  have := congrArg (mobiusAct g⁻¹) hxy
  rw [← mobiusAct_mul, ← mobiusAct_mul, inv_mul_cancel, mobiusAct_one, mobiusAct_one] at this
  exact this

private lemma preper_of_inj_periodic {α : Type*} {f : α → α} (hinj : Function.Injective f)
    {x : α} (hpre : IsPrePer f x) : ∃ k : ℕ, 0 < k ∧ f^[k] x = x := by
  have hnotinj : ¬ Function.Injective (fun n : ℕ => f^[n] x) := by
    intro h
    exact Set.infinite_range_of_injective h hpre
  simp only [Function.Injective, not_forall] at hnotinj
  rcases hnotinj with ⟨i, j, hij, hne⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hne))
  refine ⟨j - i, by omega, ?_⟩
  have heq : f^[i] (f^[j - i] x) = f^[i] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
    exact hij.symm
  exact (hinj.iterate i) heq

private lemma mobius_fix_three_scalar {K : Type*} [Field K] [DecidableEq K]
    (h : Matrix.GeneralLinearGroup (Fin 2) K)
    {x₁ x₂ x₃ : P1 K} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hf1 : mobiusAct h x₁ = x₁) (hf2 : mobiusAct h x₂ = x₂) (hf3 : mobiusAct h x₃ = x₃) :
    ∃ c : K, h.val = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  set a := h.val 0 0; set b := h.val 0 1; set c := h.val 1 0; set d := h.val 1 1
  have hfix_inf : mobiusAct h (Sum.inr ()) = Sum.inr () → c = 0 := by
    intro hfx
    simp only [mobiusAct] at hfx
    by_contra hc0
    simp only [c] at hc0
    simp [hc0] at hfx
  have hfix_fin : ∀ z : K, mobiusAct h (Sum.inl z) = Sum.inl z →
      c * z ^ 2 + (d - a) * z - b = 0 := by
    intro z hfx
    simp only [mobiusAct] at hfx
    by_cases hden : c * z + d = 0
    · simp only [c, d] at hden
      simp [hden] at hfx
    · have hden' : h.val 1 0 * z + h.val 1 1 ≠ 0 := hden
      simp only [hden', ↓reduceIte, Sum.inl.injEq] at hfx
      have hmul : a * z + b = z * (c * z + d) := (div_eq_iff hden).mp hfx
      linear_combination -hmul
  have hscalar : c = 0 → d = a → b = 0 →
      ∃ s : K, h.val = s • (1 : Matrix (Fin 2) (Fin 2) K) := by
    intro hc0 hda hb0
    refine ⟨a, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hc0, hda, hb0]
  have htwo_with_inf : ∀ z₁ z₂ : K, z₁ ≠ z₂ →
      mobiusAct h (Sum.inr ()) = Sum.inr () →
      mobiusAct h (Sum.inl z₁) = Sum.inl z₁ →
      mobiusAct h (Sum.inl z₂) = Sum.inl z₂ →
      ∃ s : K, h.val = s • (1 : Matrix (Fin 2) (Fin 2) K) := by
    intro z₁ z₂ hne hfi hf1' hf2'
    have hc0 : c = 0 := hfix_inf hfi
    have eq1 := hfix_fin z₁ hf1'
    have eq2 := hfix_fin z₂ hf2'
    have hdiff : (d - a) * (z₁ - z₂) = 0 := by
      rw [hc0] at eq1 eq2; linear_combination eq1 - eq2
    have hda : d = a := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne))
    have hb0 : b = 0 := by rw [hc0, hda] at eq1; linear_combination -eq1
    exact hscalar hc0 hda hb0
  cases x₁ with
  | inr u₁ =>
      cases u₁
      cases x₂ with
      | inr u₂ => cases u₂; exact (h12 rfl).elim
      | inl z₂ =>
          cases x₃ with
          | inr u₃ => cases u₃; exact (h13 rfl).elim
          | inl z₃ =>
              exact htwo_with_inf z₂ z₃ (fun h => h23 (congrArg Sum.inl h)) hf1 hf2 hf3
  | inl z₁ =>
      cases x₂ with
      | inr u₂ =>
          cases u₂
          cases x₃ with
          | inr u₃ => cases u₃; exact (h23 rfl).elim
          | inl z₃ =>
              exact htwo_with_inf z₁ z₃ (fun h => h13 (congrArg Sum.inl h)) hf2 hf1 hf3
      | inl z₂ =>
          cases x₃ with
          | inr u₃ =>
              cases u₃
              exact htwo_with_inf z₁ z₂ (fun h => h12 (congrArg Sum.inl h)) hf3 hf1 hf2
          | inl z₃ =>
              have hz12 : z₁ ≠ z₂ := fun h => h12 (congrArg Sum.inl h)
              have hz13 : z₁ ≠ z₃ := fun h => h13 (congrArg Sum.inl h)
              have hz23 : z₂ ≠ z₃ := fun h => h23 (congrArg Sum.inl h)
              have eq1 := hfix_fin z₁ hf1
              have eq2 := hfix_fin z₂ hf2
              have eq3 := hfix_fin z₃ hf3
              have h12' : c * (z₁ + z₂) + (d - a) = 0 := by
                have : (c * (z₁ + z₂) + (d - a)) * (z₁ - z₂) = 0 := by linear_combination eq1 - eq2
                exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hz12)
              have h13' : c * (z₁ + z₃) + (d - a) = 0 := by
                have : (c * (z₁ + z₃) + (d - a)) * (z₁ - z₃) = 0 := by linear_combination eq1 - eq3
                exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hz13)
              have hc0 : c = 0 := by
                have : c * (z₂ - z₃) = 0 := by linear_combination h12' - h13'
                exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hz23)
              have hda : d = a := by
                rw [hc0] at h12'
                exact sub_eq_zero.mp (by linear_combination h12')
              have hb0 : b = 0 := by
                rw [hc0, hda] at eq1
                linear_combination -eq1
              exact hscalar hc0 hda hb0

theorem lem_mobius_infinite_order {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] (g : Matrix.GeneralLinearGroup (Fin 2) K)
    (hinf : ∀ n : ℕ, 0 < n → ∀ c : K, (g ^ n).val ≠ c • (1 : Matrix (Fin 2) (Fin 2) K)) :
    ∀ x₁ x₂ x₃ : P1 K,
      IsPrePer (mobiusAct g) x₁ →
      IsPrePer (mobiusAct g) x₂ →
      IsPrePer (mobiusAct g) x₃ →
      x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by
  intro x₁ x₂ x₃ hp1 hp2 hp3
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h12, h13, h23⟩
  have hinj := mobiusAct_injective g
  rcases preper_of_inj_periodic hinj hp1 with ⟨k₁, hk1, hfx1⟩
  rcases preper_of_inj_periodic hinj hp2 with ⟨k₂, hk2, hfx2⟩
  rcases preper_of_inj_periodic hinj hp3 with ⟨k₃, hk3, hfx3⟩
  let N := k₁ * k₂ * k₃
  have hN : 0 < N := Nat.mul_pos (Nat.mul_pos hk1 hk2) hk3
  have hfix_mul : ∀ {x : P1 K} {k : ℕ}, (mobiusAct g)^[k] x = x →
      ∀ m : ℕ, (mobiusAct g)^[k * m] x = x := by
    intro x k hfx m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hfx, ih]
  have hf1 : mobiusAct (g ^ N) x₁ = x₁ := by
    rw [← mobiusAct_pow]
    have hEq : N = k₁ * (k₂ * k₃) := by dsimp [N]; ring
    rw [hEq]; exact hfix_mul hfx1 (k₂ * k₃)
  have hf2 : mobiusAct (g ^ N) x₂ = x₂ := by
    rw [← mobiusAct_pow]
    have hEq : N = k₂ * (k₁ * k₃) := by dsimp [N]; ring
    rw [hEq]; exact hfix_mul hfx2 (k₁ * k₃)
  have hf3 : mobiusAct (g ^ N) x₃ = x₃ := by
    rw [← mobiusAct_pow]
    have hEq : N = k₃ * (k₁ * k₂) := by dsimp [N]; ring
    rw [hEq]; exact hfix_mul hfx3 (k₁ * k₂)
  rcases mobius_fix_three_scalar (g ^ N) h12 h13 h23 hf1 hf2 hf3 with ⟨c, hc⟩
  exact hinf N hN c hc

/-! ### 6. Plücker Identity -/

theorem lem_plucker_proximity {K : Type*} [CommRing K]
    (P₀ P₁ Q₀ Q₁ β₀ β₁ : K) :
    β₀ * (P₀ * Q₁ - P₁ * Q₀) = P₀ * (β₀ * Q₁ - β₁ * Q₀) - Q₀ * (β₀ * P₁ - β₁ * P₀) ∧
    β₁ * (P₀ * Q₁ - P₁ * Q₀) = P₁ * (β₀ * Q₁ - β₁ * Q₀) - Q₁ * (β₀ * P₁ - β₁ * P₀) := by
  constructor <;> ring

/-! ### 7. Lattès & Twist-Model Algebraic Identities -/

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
     B / v₀ ^ 6 = (B / δ ^ 3) * (X ^ 6 / Y ^ 3)) := by
  have _ := h2
  have he3 : e₃ = -(e₁ + e₂) := by linear_combination hsum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA, hB, he3]; ring
  · field_simp [hδ, h3]
    rw [he3]; ring
  · rw [hA]; field_simp [hδ]
  · rw [hB]; field_simp [hδ]
  · field_simp [hδ, hxQ, hyQ]
  · field_simp [hδ, hxQ, hyQ]
  · field_simp [hδ, hxQ, hyQ]

/-! ### 8. Sharpness Remarks -/

theorem rem_coset_sharpness (d : ℕ) (hd : 2 ≤ d) :
    IsExceptional (fun z : ℚ => z ^ d) 0 ∧
    ∀ n : ℕ, ∃ e : ℕ, ((fun z : ℚ => z ^ d)^[n] 2) = (2 : ℚ) ^ e := by
  constructor
  · have hpow : ∀ m (z : ℚ), (fun w : ℚ => w ^ d)^[m] z = 0 → z = 0 := by
      intro m
      induction m with
      | zero => intro z hz; simpa using hz
      | succ m ih =>
          intro z hz
          rw [Function.iterate_succ_apply] at hz
          exact (pow_eq_zero_iff (by omega)).mp (ih _ hz)
    have hsub : backwardOrbit (fun z : ℚ => z ^ d) 0 ⊆ {0} := by
      intro z hz
      rcases Set.mem_iUnion.mp hz with ⟨m, hm⟩
      exact hpow m z hm
    exact (Set.finite_singleton (0 : ℚ)).subset hsub
  · intro n
    refine ⟨d ^ n, ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]

theorem rem_skew_sharpness :
    (∀ y : ℚ, IsPrePer (fun p : ℚ × ℚ => (p.1 ^ 2, (p.1 + 1) * p.2 ^ 2)) (-1, y)) ∧
    (∀ y : ℚ, IsPrePer (fun p : ℚ × ℚ => (p.1 ^ 2, p.2 + p.1 * p.2 ^ 2)) (0, y)) := by
  constructor
  · intro y
    let Φ₁ : ℚ × ℚ → ℚ × ℚ := fun p => (p.1 ^ 2, (p.1 + 1) * p.2 ^ 2)
    have hfix : ∀ k, Φ₁^[k] (1, 0) = (1, 0) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          norm_num [Φ₁]
    have hsub : forwardOrbit Φ₁ (-1, y) ⊆ {(-1, y), (1, 0)} := by
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => left; rfl
      | succ k =>
          right
          show Φ₁^[k + 1] (-1, y) = (1, 0)
          rw [Function.iterate_succ_apply]
          have h1 : Φ₁ (-1, y) = (1, 0) := by norm_num [Φ₁]
          rw [h1, hfix k]
    exact ((Set.finite_singleton ((1 : ℚ), (0 : ℚ))).insert (-1, y)).subset hsub
  · intro y
    let Φ₂ : ℚ × ℚ → ℚ × ℚ := fun p => (p.1 ^ 2, p.2 + p.1 * p.2 ^ 2)
    have hfix : ∀ n, Φ₂^[n] (0, y) = (0, y) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          simp [Φ₂]
    have hsub : forwardOrbit Φ₂ (0, y) ⊆ {(0, y)} := by
      rintro _ ⟨n, rfl⟩
      simp [hfix n]
    exact (Set.finite_singleton ((0 : ℚ), y)).subset hsub

end DynSUnits.TrackB
