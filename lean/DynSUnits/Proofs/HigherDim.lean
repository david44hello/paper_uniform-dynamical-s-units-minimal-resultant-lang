/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DynSUnits.Defs.Core
public import DynSUnits.Defs.Inputs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Higher-Dimensional Split, Skew-Product, and Triangular Uniformity (Section 6 / Theorem 1.5)

Complete proofs of:
- `thm_1_5_part1_split_proved` (Proposition 6.1 / Theorem 1.5(1))
- `prop_6_3_skew_rigidity_proved` (Proposition 6.3)
- `thm_1_5_part2_skew_step_proved` (Theorem 6.6 / Theorem 1.5(2))
- `thm_1_5_part3_tri_aff_step_proved` (Theorem 6.8(1) / Theorem 1.5(3))
- `thm_1_5_part3_tri_proj_proved` (Theorem 6.8(2) / Theorem 1.5(3))
-/

namespace DynSUnits.TrackA

/-! ### 1. Split Rational Maps (Proposition 6.1 / Theorem 1.5(1)) -/

private lemma splitMap_iterate {α : Type*} {N : ℕ} (fs : Fin N → (α → α))
    (P : Fin N → α) : ∀ n i, (SplitMap fs)^[n] P i = (fs i)^[n] (P i)
  | 0, _ => rfl
  | n + 1, i => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [SplitMap, splitMap_iterate fs P n i]

theorem thm_1_5_part1_split_proved {α : Type*} [DecidableEq α] {N : ℕ}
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
      Finset.univ.sum (fun i => κ i * M i) < Finset.univ.sum (fun i => h_hat i (P i))) := by
  have hiff : ∀ P : Fin N → α, IsPrePer (SplitMap fs) P ↔ ∀ i, IsPrePer (fs i) (P i) := by
    intro P
    constructor
    · intro hP i
      have himg : forwardOrbit (fs i) (P i) = (fun Q : Fin N → α => Q i) '' forwardOrbit (SplitMap fs) P := by
        ext y
        simp only [forwardOrbit, Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨n, rfl⟩
          exact ⟨(SplitMap fs)^[n] P, ⟨n, rfl⟩, splitMap_iterate fs P n i⟩
        · rintro ⟨Q, ⟨n, rfl⟩, rfl⟩
          exact ⟨n, (splitMap_iterate fs P n i).symm⟩
      rw [IsPrePer, himg]
      exact hP.image _
    · intro hall
      have hsub : forwardOrbit (SplitMap fs) P ⊆ Set.univ.pi (fun i => forwardOrbit (fs i) (P i)) := by
        rintro Q ⟨n, rfl⟩ i _
        exact ⟨n, (splitMap_iterate fs P n i).symm⟩
      exact (Set.Finite.pi (fun i => hall i)).subset hsub
  refine ⟨hiff, ?_, ?_, ?_⟩
  · intro S hS
    have hsub : S ⊆ Fintype.piFinset preperSets := by
      intro P hP
      rw [Fintype.mem_piFinset]
      intro i
      exact hpreper_mem i (P i) ((hiff P).mp (hS P hP) i)
    calc S.card
        ≤ (Fintype.piFinset preperSets).card := Finset.card_le_card hsub
      _ = Finset.univ.prod (fun i => (preperSets i).card) := Fintype.card_piFinset preperSets
      _ ≤ Finset.univ.prod B := Finset.prod_le_prod (fun i _ => hpreper_card i)
  · intro P hwand
    have hex : ∃ i, IsWandering (fs i) (P i) := by
      by_contra hall
      push Not at hall
      apply hwand
      exact (hiff P).mpr (fun i => by
        have := hall i
        unfold IsWandering at this
        push Not at this
        exact this)
    refine ⟨hex, ?_⟩
    intro i hi
    have hlt := hdl i (P i) hi
    have hle : h_hat i (P i) ≤ Finset.univ.sum (fun j => h_hat j (P j)) :=
      Finset.single_le_sum (fun j _ => hh_nonneg j (P j)) (Finset.mem_univ i)
    linarith
  · intro P hall hN
    have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    exact Finset.sum_lt_sum_of_nonempty hne (fun i _ => hdl i (P i) (hall i))

/-! ### 2. Globally Regular Skew Rigidity (Proposition 6.3) -/

theorem prop_6_3_skew_rigidity_proved (a e : ℕ) (he : 1 ≤ e) (hres : 2 * e * a = 0) : a = 0 := by
  have h2e : 2 * e ≠ 0 := by omega
  rcases Nat.mul_eq_zero.mp hres with h | h
  · exact (h2e h).elim
  · exact h

/-! ### 3. Skew-Product & Affine Triangular Induction Helpers (Theorems 6.6 & 6.8(1)) -/

private def composeSeq {Base Fiber : Type*}
    (baseMap : Base → Base) (fiberMap : Base → Fiber → Fiber)
    (b : Base) (start len : ℕ) : Fiber → Fiber :=
  (List.range len).foldl (fun acc m => fiberMap (baseMap^[start + m] b) ∘ acc) id

private lemma composeSeq_zero {Base Fiber : Type*}
    (baseMap : Base → Base) (fiberMap : Base → Fiber → Fiber)
    (b : Base) (start : ℕ) :
    composeSeq baseMap fiberMap b start 0 = id := rfl

private lemma composeSeq_succ {Base Fiber : Type*}
    (baseMap : Base → Base) (fiberMap : Base → Fiber → Fiber)
    (b : Base) (start len : ℕ) :
    composeSeq baseMap fiberMap b start (len + 1) =
      fiberMap (baseMap^[start + len] b) ∘ composeSeq baseMap fiberMap b start len := by
  simp [composeSeq, List.range_succ]

private lemma skew_iter_fst {Base Fiber : Type*}
    (baseMap : Base → Base) (fiberMap : Base → Fiber → Fiber)
    (p : Base × Fiber) :
    ∀ n, ((fun q : Base × Fiber => (baseMap q.1, fiberMap q.1 q.2))^[n] p).1 = baseMap^[n] p.1
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [skew_iter_fst baseMap fiberMap p n]

private lemma skew_iter_snd_add {Base Fiber : Type*}
    (baseMap : Base → Base) (fiberMap : Base → Fiber → Fiber)
    (p : Base × Fiber) (start : ℕ) :
    ∀ len,
      ((fun q : Base × Fiber => (baseMap q.1, fiberMap q.1 q.2))^[start + len] p).2 =
        composeSeq baseMap fiberMap p.1 start len
          (((fun q : Base × Fiber => (baseMap q.1, fiberMap q.1 q.2))^[start] p).2)
  | 0 => by simp [composeSeq_zero]
  | len + 1 => by
      rw [← Nat.add_assoc, Function.iterate_succ_apply', composeSeq_succ, Function.comp_apply]
      simp only [skew_iter_fst, skew_iter_snd_add baseMap fiberMap p start len]

private lemma skew_iter_return {Base Fiber : Type*}
    (baseMap : Base → Base) (fiberMap : Base → Fiber → Fiber)
    (p : Base × Fiber) (j k : ℕ) (hper : baseMap^[j + k] p.1 = baseMap^[j] p.1) :
    ∀ m,
      ((fun q : Base × Fiber => (baseMap q.1, fiberMap q.1 q.2))^[j + m * k] p).2 =
        (composeSeq baseMap fiberMap p.1 j k)^[m] (composeSeq baseMap fiberMap p.1 0 j p.2)
  | 0 => by
      have h := skew_iter_snd_add baseMap fiberMap p 0 j
      simpa using h
  | m + 1 => by
      have hper_shift : ∀ r, baseMap^[j + m * k + r] p.1 = baseMap^[j + r] p.1 := by
        intro r
        have hbase_m : ∀ q, baseMap^[j + q * k] p.1 = baseMap^[j] p.1 := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
              have h1 : j + (q + 1) * k = (j + q * k) + k := by ring
              rw [h1, Nat.add_comm (j + q * k) k, Function.iterate_add_apply, ih,
                  ← Function.iterate_add_apply, Nat.add_comm k j, hper]
        rw [Nat.add_comm (j + m * k) r, Function.iterate_add_apply, hbase_m m,
            ← Function.iterate_add_apply, Nat.add_comm r j]
      have hcomp_eq :
          composeSeq baseMap fiberMap p.1 (j + m * k) k =
            composeSeq baseMap fiberMap p.1 j k := by
        have hgen : ∀ l, composeSeq baseMap fiberMap p.1 (j + m * k) l =
            composeSeq baseMap fiberMap p.1 j l := by
          intro l
          induction l with
          | zero => rfl
          | succ l ih =>
              rw [composeSeq_succ, composeSeq_succ, ih, hper_shift l]
        exact hgen k
      have hstep := skew_iter_snd_add baseMap fiberMap p (j + m * k) k
      have hidx : j + (m + 1) * k = (j + m * k) + k := by ring
      rw [hidx, hstep, hcomp_eq, Function.iterate_succ_apply',
          skew_iter_return baseMap fiberMap p j k hper m]

private lemma pigeonhole_orbit {Base : Type*} (baseMap : Base → Base)
    (baseND : Set Base) (hfin : baseND.Finite) (hclosed : ∀ b ∈ baseND, baseMap b ∈ baseND)
    (b : Base) (hb : b ∈ baseND) :
    ∃ j k : ℕ, 0 < k ∧ j + k ≤ Set.ncard baseND ∧ baseMap^[j + k] b = baseMap^[j] b := by
  have horb : ∀ n : ℕ, baseMap^[n] b ∈ baseND := by
    intro n
    induction n with
    | zero => simpa using hb
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hclosed _ ih
  let S := hfin.toFinset
  have hScard : S.card = Set.ncard baseND := by
    rw [Set.ncard_eq_toFinset_card baseND hfin]
  let g : Fin (S.card + 1) → S := fun i => ⟨baseMap^[i.val] b, hfin.mem_toFinset.mpr (horb i.val)⟩
  have hnotinj : ¬ Function.Injective g := by
    intro hinj
    have hle := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i₁, i₂, heq, hne⟩
  have hval_eq : baseMap^[i₁.val] b = baseMap^[i₂.val] b := congrArg Subtype.val heq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · refine ⟨i₁.val, i₂.val - i₁.val, by omega, ?_, ?_⟩
    · rw [← hScard]; omega
    · have : i₁.val + (i₂.val - i₁.val) = i₂.val := by omega
      rw [this, hval_eq]
  · refine ⟨i₂.val, i₁.val - i₂.val, by omega, ?_, ?_⟩
    · rw [← hScard]; omega
    · have : i₂.val + (i₁.val - i₂.val) = i₁.val := by omega
      rw [this, hval_eq.symm]

private lemma preimage_composeSeq_card {Base Fiber : Type*} {dLast : ℕ}
    (S : SkewTowerStep Base Fiber dLast)
    (b : Base) (hb : b ∈ S.baseND) :
    ∀ len (W : Set Fiber), W.Finite →
      (composeSeq S.baseMap S.fiberMap b 0 len ⁻¹' W).Finite ∧
      Set.ncard (composeSeq S.baseMap S.fiberMap b 0 len ⁻¹' W) ≤ dLast ^ len * Set.ncard W
  | 0, W, hW => by
      simp [composeSeq_zero, hW]
  | len + 1, W, hW => by
      rw [composeSeq_succ, Set.preimage_comp]
      have hb_len : S.baseMap^[0 + len] b ∈ S.baseND := by
        have horb : ∀ n, S.baseMap^[n] b ∈ S.baseND := by
          intro n
          induction n with
          | zero => simpa using hb
          | succ n ih => rw [Function.iterate_succ_apply']; exact S.baseND_closed _ ih
        exact horb (0 + len)
      let W1 := S.fiberMap (S.baseMap^[0 + len] b) ⁻¹' W
      have hW1_eq : W1 = ⋃ y ∈ W, {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = y} := by
        ext z; simp [W1]
      have hW1_fin : W1.Finite := by
        rw [hW1_eq]
        exact hW.biUnion (fun y _ => (S.fiberMap_preimage_card _ hb_len y).2)
      have hW1_card : Set.ncard W1 ≤ dLast * Set.ncard W := by
        classical
        let Wfin := hW.toFinset
        have hW1_eq' : W1 = ⋃ y ∈ Wfin, {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = y} := by
          ext z; simp [W1, Wfin, hW.mem_toFinset]
        have hbi : Set.ncard (⋃ y ∈ (Wfin : Set Fiber), {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = y}) ≤
            Wfin.sum (fun y => Set.ncard {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = y}) := by
          clear hW1_eq hW1_eq' hW1_fin
          induction Wfin using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
              have hfin1 : {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = a}.Finite :=
                (S.fiberMap_preimage_card _ hb_len a).2
              have hfin2 : (⋃ y ∈ (s : Set Fiber), {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = y}).Finite :=
                s.finite_toSet.biUnion (fun y _ => (S.fiberMap_preimage_card _ hb_len y).2)
              calc Set.ncard ({z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = a} ∪
                      ⋃ y ∈ (s : Set Fiber), {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = y})
                  ≤ Set.ncard {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = a} +
                    Set.ncard (⋃ y ∈ (s : Set Fiber), {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = y}) :=
                      Set.ncard_union_le _ _
                _ ≤ Set.ncard {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = a} +
                    s.sum (fun y => Set.ncard {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = y}) :=
                      Nat.add_le_add_left ih _
        rw [hW1_eq']
        calc Set.ncard (⋃ y ∈ (Wfin : Set Fiber), {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = y})
            ≤ Wfin.sum (fun y => Set.ncard {z : Fiber | S.fiberMap (S.baseMap^[0 + len] b) z = y}) := hbi
          _ ≤ Wfin.sum (fun _ => dLast) := by
              refine Finset.sum_le_sum (fun y _ => ?_)
              exact le_trans (S.fiberMap_preimage_card _ hb_len y).1 (S.fiberDeg_bounds _ hb_len).2
          _ = Wfin.card * dLast := by simp
          _ = dLast * Set.ncard W := by
              rw [Nat.mul_comm, Set.ncard_eq_toFinset_card W hW]
      obtain ⟨hfin_rec, hcard_rec⟩ := preimage_composeSeq_card S b hb len W1 hW1_fin
      refine ⟨hfin_rec, ?_⟩
      calc Set.ncard (composeSeq S.baseMap S.fiberMap b 0 len ⁻¹' W1)
          ≤ dLast ^ len * Set.ncard W1 := hcard_rec
        _ ≤ dLast ^ len * (dLast * Set.ncard W) := Nat.mul_le_mul_left _ hW1_card
        _ = dLast ^ (len + 1) * Set.ncard W := by ring

private lemma skew_step_general {Base Fiber : Type*} {dLast : ℕ} (hdLast : 1 ≤ dLast)
    (S : SkewTowerStep Base Fiber dLast) (B_prev R_bound : ℕ)
    (hbase_fin : S.baseND.Finite) (hbase_card : Set.ncard S.baseND ≤ B_prev)
    (hfib_ret : ∀ (b : Base), (∃ y : Fiber, (b, y) ∈ S.ndPair) →
      ∀ (j k : ℕ), 0 < k → j + k ≤ B_prev → S.baseMap^[j + k] b = S.baseMap^[j] b →
      let Rb := composeSeq S.baseMap S.fiberMap b j k
      Set.ncard {w : Fiber | IsPrePer Rb w} ≤ R_bound ∧ {w : Fiber | IsPrePer Rb w}.Finite) :
    S.ndPair.Finite ∧ Set.ncard S.ndPair ≤ B_prev * dLast ^ (B_prev - 1) * R_bound := by
  classical
  have hfiber_bound : ∀ b ∈ S.baseND,
      let Fb : Set (Base × Fiber) := {p | p ∈ S.ndPair ∧ p.1 = b}
      Fb.Finite ∧ Set.ncard Fb ≤ dLast ^ (B_prev - 1) * R_bound := by
    intro b hb
    by_cases hsupp : ∃ y : Fiber, (b, y) ∈ S.ndPair
    · obtain ⟨j, k, hk_pos, hjk_le, hper⟩ := pigeonhole_orbit S.baseMap S.baseND hbase_fin S.baseND_closed b hb
      have hjk_B : j + k ≤ B_prev := le_trans hjk_le hbase_card
      have hj_le : j ≤ B_prev - 1 := by omega
      let Rb := composeSeq S.baseMap S.fiberMap b j k
      let Tb := composeSeq S.baseMap S.fiberMap b 0 j
      obtain ⟨hW_card, hW_fin⟩ := hfib_ret b hsupp j k hk_pos hjk_B hper
      obtain ⟨hPre_fin, hPre_card⟩ := preimage_composeSeq_card S b hb j {w | IsPrePer Rb w} hW_fin
      have hsub : {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = b} ⊆
          (fun y : Fiber => (b, y)) '' (Tb ⁻¹' {w | IsPrePer Rb w}) := by
        rintro ⟨b', y⟩ ⟨hnd, hb'⟩
        dsimp only at hb'
        subst hb'
        refine ⟨y, ?_, rfl⟩
        show IsPrePer Rb (Tb y)
        have hpre_pair := S.ndPair_preper (b', y) hnd
        have horb_sub : forwardOrbit Rb (Tb y) ⊆
            Prod.snd '' forwardOrbit (fun q : Base × Fiber => (S.baseMap q.1, S.fiberMap q.1 q.2)) (b', y) := by
          rintro w ⟨m, rfl⟩
          refine ⟨(fun q : Base × Fiber => (S.baseMap q.1, S.fiberMap q.1 q.2))^[j + m * k] (b', y),
            ⟨j + m * k, rfl⟩, ?_⟩
          exact skew_iter_return S.baseMap S.fiberMap (b', y) j k hper m
        exact (hpre_pair.image Prod.snd).subset horb_sub
      have himg_fin : ((fun y : Fiber => (b, y)) '' (Tb ⁻¹' {w | IsPrePer Rb w})).Finite :=
        hPre_fin.image _
      refine ⟨himg_fin.subset hsub, ?_⟩
      calc Set.ncard {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = b}
          ≤ Set.ncard ((fun y : Fiber => (b, y)) '' (Tb ⁻¹' {w | IsPrePer Rb w})) :=
            Set.ncard_le_ncard hsub himg_fin
        _ ≤ Set.ncard (Tb ⁻¹' {w | IsPrePer Rb w}) := Set.ncard_image_le hPre_fin
        _ ≤ dLast ^ j * Set.ncard {w | IsPrePer Rb w} := hPre_card
        _ ≤ dLast ^ (B_prev - 1) * R_bound :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hdLast hj_le) hW_card
    · have hempty : {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = b} = ∅ := by
        ext ⟨b', y⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hnd, rfl⟩
        exact hsupp ⟨y, hnd⟩
      rw [hempty]
      exact ⟨Set.finite_empty, by simp⟩
  let Bfin := hbase_fin.toFinset
  have hnd_eq : S.ndPair = ⋃ b ∈ (Bfin : Set Base), {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = b} := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, Bfin, hbase_fin.mem_toFinset]
    constructor
    · intro hp; exact ⟨p.1, S.ndPair_proj p hp, hp, rfl⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hnd_fin : S.ndPair.Finite := by
    rw [hnd_eq]
    exact Bfin.finite_toSet.biUnion (fun b hb =>
      (hfiber_bound b (hbase_fin.mem_toFinset.mp hb)).1)
  refine ⟨hnd_fin, ?_⟩
  have hsum_le : Set.ncard (⋃ b ∈ (Bfin : Set Base), {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = b}) ≤
      Bfin.sum (fun b => Set.ncard {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = b}) := by
    induction Bfin using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
        calc Set.ncard ({p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = a} ∪
                ⋃ b ∈ (s : Set Base), {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = b})
            ≤ Set.ncard {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = a} +
              Set.ncard (⋃ b ∈ (s : Set Base), {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = b}) :=
                Set.ncard_union_le _ _
          _ ≤ Set.ncard {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = a} +
              s.sum (fun b => Set.ncard {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = b}) :=
                Nat.add_le_add_left ih _
  rw [hnd_eq]
  calc Set.ncard (⋃ b ∈ (Bfin : Set Base), {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = b})
      ≤ Bfin.sum (fun b => Set.ncard {p : Base × Fiber | p ∈ S.ndPair ∧ p.1 = b}) := hsum_le
    _ ≤ Bfin.sum (fun _ => dLast ^ (B_prev - 1) * R_bound) := by
        refine Finset.sum_le_sum (fun b hb => ?_)
        exact (hfiber_bound b (hbase_fin.mem_toFinset.mp hb)).2
    _ = Bfin.card * (dLast ^ (B_prev - 1) * R_bound) := by simp
    _ = Set.ncard S.baseND * (dLast ^ (B_prev - 1) * R_bound) := by
        rw [Set.ncard_eq_toFinset_card S.baseND hbase_fin]
    _ ≤ B_prev * (dLast ^ (B_prev - 1) * R_bound) :=
        Nat.mul_le_mul_right _ hbase_card
    _ = B_prev * dLast ^ (B_prev - 1) * R_bound := by ring

theorem thm_1_5_part2_skew_step_proved {Base Fiber : Type*} {dLast : ℕ} (hdLast : 1 ≤ dLast)
    (S : SkewTowerStep Base Fiber dLast) (B_prev : ℕ)
    (hbase_fin : S.baseND.Finite) (hbase_card : Set.ncard S.baseND ≤ B_prev)
    (maxReturn : ℕ)
    (hret : ∀ m, 2 ≤ m → m ≤ dLast ^ B_prev → S.returnBound m ≤ maxReturn) :
    S.ndPair.Finite ∧
    Set.ncard S.ndPair ≤ B_prev * dLast ^ (B_prev - 1) * max 2 maxReturn := by
  refine skew_step_general hdLast S B_prev (max 2 maxReturn) hbase_fin hbase_card ?_
  intro b hsupp j k hk_pos hjk_B hper
  obtain ⟨y0, hy0⟩ := hsupp
  have hb : b ∈ S.baseND := S.ndPair_proj (b, y0) hy0
  obtain ⟨hcard, hfin⟩ := S.return_preper_bound b ⟨y0, hy0⟩ j k hk_pos hper
  have horb : ∀ n, S.baseMap^[n] b ∈ S.baseND := by
    intro n
    induction n with
    | zero => simpa using hb
    | succ n ih => rw [Function.iterate_succ_apply']; exact S.baseND_closed _ ih
  let degR := (Finset.range k).prod (fun m => S.fiberDeg (S.baseMap^[j + m] b))
  have hdeg_ge : 1 ≤ degR := by
    have : 1 = (Finset.range k).prod (fun _ => 1) := by simp
    rw [this]
    exact Finset.prod_le_prod (fun m _ => (S.fiberDeg_bounds _ (horb (j + m))).1)
  have hdeg_le : degR ≤ dLast ^ B_prev := by
    calc degR ≤ (Finset.range k).prod (fun _ => dLast) :=
          Finset.prod_le_prod (fun m _ => (S.fiberDeg_bounds _ (horb (j + m))).2)
      _ = dLast ^ k := by simp
      _ ≤ dLast ^ B_prev := Nat.pow_le_pow_right hdLast (by omega)
  refine ⟨?_, hfin⟩
  change Set.ncard {w : Fiber | IsPrePer _ w} ≤ (if degR = 1 then 2 else S.returnBound degR) at hcard
  split_ifs at hcard with h1
  · exact le_trans hcard (le_max_left 2 maxReturn)
  · have h2 : 2 ≤ degR := by omega
    exact le_trans hcard (le_trans (hret degR h2 hdeg_le) (le_max_right 2 maxReturn))

theorem thm_1_5_part3_tri_aff_step_proved {Base Fiber : Type*} {dLast : ℕ} (hdLast : 2 ≤ dLast)
    (S : SkewTowerStep Base Fiber dLast) (B_prev : ℕ)
    (hbase_fin : S.baseND.Finite) (hbase_card : Set.ncard S.baseND ≤ B_prev)
    (_hdeg_exact : ∀ b ∈ S.baseND, S.fiberDeg b = dLast)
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
        ((Finset.Icc 1 B_prev).image (fun k => Beff (dLast ^ k))).sup id := by
  refine skew_step_general (by omega) S B_prev
    (((Finset.Icc 1 B_prev).image (fun k => Beff (dLast ^ k))).sup id) hbase_fin hbase_card ?_
  intro b hsupp j k hk_pos hjk_B hper
  obtain ⟨hcard, hfin⟩ := hret_exact b hsupp j k hk_pos hper
  have hk_mem : k ∈ Finset.Icc 1 B_prev := Finset.mem_Icc.mpr ⟨hk_pos, by omega⟩
  have hle_sup : Beff (dLast ^ k) ≤ ((Finset.Icc 1 B_prev).image (fun m => Beff (dLast ^ m))).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem (fun m => Beff (dLast ^ m)) hk_mem)
  exact ⟨le_trans hcard hle_sup, hfin⟩

/-! ### 4. Projective Triangular Homogeneous Endomorphisms of `ℙ^N` (Theorem 6.8(2)) -/

theorem thm_1_5_part3_tri_proj_proved {K : Type*} [Field K] {N d : ℕ} (_hd : 2 ≤ d)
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
    Finset.univ.sum strataPrePer ≤ B_proj Beff d D N := by
  constructor
  · intro X hFX
    by_contra hXne
    have hex : ∃ n : ℕ, ∃ h : n < N + 1, X ⟨n, h⟩ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hXne
      ext i
      exact hnone i.val i.isLt
    classical
    let r := Nat.find hex
    have hr_spec : ∃ h : r < N + 1, X ⟨r, h⟩ ≠ 0 := Nat.find_spec hex
    rcases hr_spec with ⟨hr_lt, hXr_ne⟩
    have hprev_zero : ∀ j : Fin (N + 1), j < ⟨r, hr_lt⟩ → X j = 0 := by
      intro j hj
      by_contra hjne
      have hmin := Nat.find_min hex (show j.val < r from hj)
      exact hmin ⟨j.isLt, hjne⟩
    have hFr := hdiag ⟨r, hr_lt⟩ X hprev_zero
    have hzero := hFX ⟨r, hr_lt⟩
    rw [hFr] at hzero
    have hprod_ne : a ⟨r, hr_lt⟩ * (X ⟨r, hr_lt⟩) ^ d ≠ 0 :=
      mul_ne_zero (ha ⟨r, hr_lt⟩) (pow_ne_zero d hXr_ne)
    exact hprod_ne hzero
  · rw [Fin.sum_univ_castSucc, B_proj]
    have hsum_aff :
        (Finset.univ.sum fun r : Fin N => strataPrePer r.castSucc) ≤
          (Finset.range N).sum fun m => B_aff Beff D m (fun _ => d) := by
      calc (Finset.univ.sum fun r : Fin N => strataPrePer r.castSucc)
          ≤ Finset.univ.sum (fun r : Fin N => B_aff Beff D (N - 1 - r.val) (fun _ => d)) :=
            Finset.sum_le_sum (fun r _ => hstrata_aff r)
        _ = (Finset.range N).sum (fun k => B_aff Beff D (N - 1 - k) (fun _ => d)) := by
            rw [← Fin.sum_univ_eq_sum_range (fun k => B_aff Beff D (N - 1 - k) (fun _ => d)) N]
        _ = (Finset.range N).sum (fun m => B_aff Beff D m (fun _ => d)) := by
            exact Finset.sum_range_reflect (fun m => B_aff Beff D m (fun _ => d)) N
    omega

end DynSUnits.TrackA
