/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DynSUnits.Defs.Core

@[expose] public section

/-!
# Depth-5 Preimage Lemma and Periodic Off-Cycle Branch

Unconditional proofs of `lem_depth5_three_preimages` and `lem_depth5_periodic_off_cycle`
from surjectivity and the Riemann--Hurwitz at-most-two-singleton-fibers property.
-/

namespace DynSUnits.TrackB

private lemma exists_iterate_preimage {α : Type*} {f : α → α} (hsurj : Function.Surjective f)
    (k : ℕ) (y : α) : ∃ x, f^[k] x = y :=
  (hsurj.iterate k) y

private lemma not_finite_preimage_closed {α : Type*} {f : α → α}
    (hsurj : Function.Surjective f) {β : α} (hβ : IsNonExceptional f β)
    (k : ℕ) (S : Set α) (hS_fin : S.Finite)
    (hS_base : preimageSet f k β ⊆ S)
    (hS_closed : ∀ x, f x ∈ S → x ∈ S) : False := by
  have hge : ∀ n, preimageSet f (k + n) β ⊆ S := by
    intro n
    induction n with
    | zero => simpa using hS_base
    | succ n ih =>
        intro x hx
        apply hS_closed
        apply ih
        change f^[k + n] (f x) = β
        rw [← Function.iterate_succ_apply]
        exact hx
  have hsub : backwardOrbit f β ⊆ S ∪ ⋃ i ∈ (Finset.range (k + 1) : Set ℕ), (f^[i]) '' S := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨m, hm⟩
    by_cases hkm : k ≤ m
    · left
      have hmeq : m = k + (m - k) := (Nat.add_sub_cancel' hkm).symm
      rw [hmeq] at hm
      exact hge (m - k) hm
    · right
      push Not at hkm
      rcases exists_iterate_preimage hsurj (k - m) z with ⟨w, hw⟩
      have hwS : w ∈ S := by
        apply hS_base
        change f^[k] w = β
        have hk_eq : k = m + (k - m) := (Nat.add_sub_cancel' (Nat.le_of_lt hkm)).symm
        rw [hk_eq, Function.iterate_add_apply, hw]
        exact hm
      refine Set.mem_iUnion₂.mpr ⟨k - m, ?_, ⟨w, hwS, hw⟩⟩
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
  have hfin : (S ∪ ⋃ i ∈ (Finset.range (k + 1) : Set ℕ), (f^[i]) '' S).Finite := by
    refine hS_fin.union ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun i _ => hS_fin.image _
  exact hβ (hfin.subset hsub)

private lemma lift_two {α : Type*} {f : α → α} (hsurj : Function.Surjective f)
    {m : ℕ} {β a b : α} (hab : a ≠ b) (ha : f^[m] a = β) (hb : f^[m] b = β) :
    ∃ a' b', a' ≠ b' ∧ f^[m + 1] a' = β ∧ f^[m + 1] b' = β := by
  rcases hsurj a with ⟨a', ha'⟩
  rcases hsurj b with ⟨b', hb'⟩
  refine ⟨a', b', ?_, ?_, ?_⟩
  · intro h
    apply hab
    rw [← ha', ← hb', h]
  · rw [Function.iterate_succ_apply, ha']; exact ha
  · rw [Function.iterate_succ_apply, hb']; exact hb

private lemma lift_three {α : Type*} {f : α → α} (hsurj : Function.Surjective f)
    {m : ℕ} {β a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : f^[m] a = β) (hb : f^[m] b = β) (hc : f^[m] c = β) :
    ∃ a' b' c', a' ≠ b' ∧ a' ≠ c' ∧ b' ≠ c' ∧
      f^[m + 1] a' = β ∧ f^[m + 1] b' = β ∧ f^[m + 1] c' = β := by
  rcases hsurj a with ⟨a', ha'⟩
  rcases hsurj b with ⟨b', hb'⟩
  rcases hsurj c with ⟨c', hc'⟩
  refine ⟨a', b', c', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hab (by rw [← ha', ← hb', h])
  · intro h; exact hac (by rw [← ha', ← hc', h])
  · intro h; exact hbc (by rw [← hb', ← hc', h])
  · rw [Function.iterate_succ_apply, ha']; exact ha
  · rw [Function.iterate_succ_apply, hb']; exact hb
  · rw [Function.iterate_succ_apply, hc']; exact hc

private lemma depth3_two_preimages {α : Type*} (f : α → α)
    (hsurj : Function.Surjective f) (hrh : AtMostTwoSingletonFibers f)
    (β : α) (hβ : IsNonExceptional f β) :
    ∃ a₁ a₂ : α, a₁ ≠ a₂ ∧ f^[3] a₁ = β ∧ f^[3] a₂ = β := by
  by_contra hno
  push Not at hno
  have hsub3 : (preimageSet f 3 β).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    exact hno x y hxy hx hy
  have hsub2 : (preimageSet f 2 β).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    rcases lift_two hsurj hxy hx hy with ⟨x', y', hne, hx', hy'⟩
    exact hne (hsub3 hx' hy')
  have hsub1 : (preimageSet f 1 β).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    rcases lift_two hsurj hxy hx hy with ⟨x', y', hne, hx', hy'⟩
    exact hne (hsub2 hx' hy')
  rcases hsurj β with ⟨w₁, hw₁⟩
  rcases hsurj w₁ with ⟨w₂, hw₂⟩
  have hfib0 : (f ⁻¹' {β}).Subsingleton := by
    intro x hx y hy
    exact hsub1 (by change f^[1] x = β; simpa using hx) (by change f^[1] y = β; simpa using hy)
  have hfib1 : (f ⁻¹' {w₁}).Subsingleton := by
    intro x hx y hy
    have hx' : f^[2] x = β := by
      rw [Function.iterate_succ_apply, Set.mem_preimage.mp hx]; simpa using hw₁
    have hy' : f^[2] y = β := by
      rw [Function.iterate_succ_apply, Set.mem_preimage.mp hy]; simpa using hw₁
    exact hsub2 hx' hy'
  have hfib2 : (f ⁻¹' {w₂}).Subsingleton := by
    intro x hx y hy
    have hx' : f^[3] x = β := by
      rw [Function.iterate_succ_apply, Set.mem_preimage.mp hx,
          Function.iterate_succ_apply, hw₂]; simpa using hw₁
    have hy' : f^[3] y = β := by
      rw [Function.iterate_succ_apply, Set.mem_preimage.mp hy,
          Function.iterate_succ_apply, hw₂]; simpa using hw₁
    exact hsub3 hx' hy'
  have hcase := hrh β w₁ w₂ hfib0 hfib1 hfib2
  rcases hcase with h01 | h02 | h12
  · apply not_finite_preimage_closed hsurj hβ 0 {β} (Set.finite_singleton β)
    · intro x hx; simpa [preimageSet] using hx
    · intro x hx
      have hx' : x ∈ f ⁻¹' {β} := hx
      have hw1' : w₁ ∈ f ⁻¹' {β} := hw₁
      have : x = w₁ := hfib0 hx' hw1'
      rw [this, ← h01]; rfl
  · apply not_finite_preimage_closed hsurj hβ 0 {β, w₁} ((Set.finite_singleton w₁).insert β)
    · intro x hx; left; simpa [preimageSet] using hx
    · intro x hx
      rcases hx with hx | hx
      · right
        exact hfib0 hx hw₁
      · left
        have hx' : x = w₂ := hfib1 hx hw₂
        rw [hx', ← h02]
  · have h01 : β = w₁ := calc β = f w₁ := hw₁.symm
      _ = f w₂ := by rw [h12]
      _ = w₁ := hw₂
    apply not_finite_preimage_closed hsurj hβ 0 {β} (Set.finite_singleton β)
    · intro x hx; simpa [preimageSet] using hx
    · intro x hx
      have : x = w₁ := hfib0 hx hw₁
      rw [this, ← h01]; rfl

theorem lem_depth5_three_preimages {α : Type*} (f : α → α)
    (hsurj : Function.Surjective f) (hrh : AtMostTwoSingletonFibers f)
    (β : α) (hβ : IsNonExceptional f β) :
    ∃ θ₁ θ₂ θ₃ : α, θ₁ ≠ θ₂ ∧ θ₁ ≠ θ₃ ∧ θ₂ ≠ θ₃ ∧
      f^[5] θ₁ = β ∧ f^[5] θ₂ = β ∧ f^[5] θ₃ = β := by
  by_contra hno5
  have hno4 : ¬ ∃ u₁ u₂ u₃ : α, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      f^[4] u₁ = β ∧ f^[4] u₂ = β ∧ f^[4] u₃ = β := by
    rintro ⟨u₁, u₂, u₃, h12, h13, h23, hu1, hu2, hu3⟩
    exact hno5 (lift_three hsurj h12 h13 h23 hu1 hu2 hu3)
  have hno3 : ¬ ∃ u₁ u₂ u₃ : α, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      f^[3] u₁ = β ∧ f^[3] u₂ = β ∧ f^[3] u₃ = β := by
    rintro ⟨u₁, u₂, u₃, h12, h13, h23, hu1, hu2, hu3⟩
    exact hno4 (lift_three hsurj h12 h13 h23 hu1 hu2 hu3)
  rcases depth3_two_preimages f hsurj hrh β hβ with ⟨a₁, a₂, ha12, ha1, ha2⟩
  rcases hsurj a₁ with ⟨b₁, hb1⟩
  rcases hsurj a₂ with ⟨b₂, hb2⟩
  have hb12 : b₁ ≠ b₂ := fun h => ha12 (by rw [← hb1, ← hb2, h])
  have hb1_4 : f^[4] b₁ = β := by rw [Function.iterate_succ_apply, hb1]; exact ha1
  have hb2_4 : f^[4] b₂ = β := by rw [Function.iterate_succ_apply, hb2]; exact ha2
  have hfib_a1 : (f ⁻¹' {a₁}).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    have hx4 : f^[4] x = β := by rw [Function.iterate_succ_apply, Set.mem_preimage.mp hx]; exact ha1
    have hy4 : f^[4] y = β := by rw [Function.iterate_succ_apply, Set.mem_preimage.mp hy]; exact ha1
    have hxb : x ≠ b₂ := fun h => ha12 (by rw [← Set.mem_preimage.mp hx, h, hb2])
    have hyb : y ≠ b₂ := fun h => ha12 (by rw [← Set.mem_preimage.mp hy, h, hb2])
    exact hno4 ⟨x, y, b₂, hxy, hxb, hyb, hx4, hy4, hb2_4⟩
  have hfib_a2 : (f ⁻¹' {a₂}).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    have hx4 : f^[4] x = β := by rw [Function.iterate_succ_apply, Set.mem_preimage.mp hx]; exact ha2
    have hy4 : f^[4] y = β := by rw [Function.iterate_succ_apply, Set.mem_preimage.mp hy]; exact ha2
    have hxb : x ≠ b₁ := fun h => ha12 (by rw [← hb1, ← h, Set.mem_preimage.mp hx])
    have hyb : y ≠ b₁ := fun h => ha12 (by rw [← hb1, ← h, Set.mem_preimage.mp hy])
    exact hno4 ⟨x, y, b₁, hxy, hxb, hyb, hx4, hy4, hb1_4⟩
  rcases hsurj b₁ with ⟨c₁, hc1⟩
  rcases hsurj b₂ with ⟨c₂, hc2⟩
  have hc1_5 : f^[5] c₁ = β := by rw [Function.iterate_succ_apply, hc1]; exact hb1_4
  have hc2_5 : f^[5] c₂ = β := by rw [Function.iterate_succ_apply, hc2]; exact hb2_4
  have hfib_b1 : (f ⁻¹' {b₁}).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    have hx5 : f^[5] x = β := by rw [Function.iterate_succ_apply, Set.mem_preimage.mp hx]; exact hb1_4
    have hy5 : f^[5] y = β := by rw [Function.iterate_succ_apply, Set.mem_preimage.mp hy]; exact hb1_4
    have hxc : x ≠ c₂ := fun h => hb12 (by rw [← Set.mem_preimage.mp hx, h, hc2])
    have hyc : y ≠ c₂ := fun h => hb12 (by rw [← Set.mem_preimage.mp hy, h, hc2])
    exact hno5 ⟨x, y, c₂, hxy, hxc, hyc, hx5, hy5, hc2_5⟩
  have hfib_b2 : (f ⁻¹' {b₂}).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    have hx5 : f^[5] x = β := by rw [Function.iterate_succ_apply, Set.mem_preimage.mp hx]; exact hb2_4
    have hy5 : f^[5] y = β := by rw [Function.iterate_succ_apply, Set.mem_preimage.mp hy]; exact hb2_4
    have hxc : x ≠ c₁ := fun h => hb12 (by rw [← hc1, ← h, Set.mem_preimage.mp hx])
    have hyc : y ≠ c₁ := fun h => hb12 (by rw [← hc1, ← h, Set.mem_preimage.mp hy])
    exact hno5 ⟨x, y, c₁, hxy, hxc, hyc, hx5, hy5, hc1_5⟩
  have hb1_mem : b₁ = a₁ ∨ b₁ = a₂ := by
    rcases hrh a₁ a₂ b₁ hfib_a1 hfib_a2 hfib_b1 with h | h | h
    · exact (ha12 h).elim
    · left; exact h.symm
    · right; exact h.symm
  have hb2_mem : b₂ = a₁ ∨ b₂ = a₂ := by
    rcases hrh a₁ a₂ b₂ hfib_a1 hfib_a2 hfib_b2 with h | h | h
    · exact (ha12 h).elim
    · left; exact h.symm
    · right; exact h.symm
  apply not_finite_preimage_closed hsurj hβ 3 {a₁, a₂} ((Set.finite_singleton a₂).insert a₁)
  · intro x hx
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact hno3 ⟨a₁, a₂, x, ha12, Ne.symm hnot.1, Ne.symm hnot.2, ha1, ha2, hx⟩
  · intro x hx
    rcases hx with hx | hx
    · have : x = b₁ := hfib_a1 hx hb1
      rw [this]; exact hb1_mem
    · have : x = b₂ := hfib_a2 hx hb2
      rw [this]; exact hb2_mem

private lemma cycle_inj {α : Type*} {f : α → α} {β : α} {p : ℕ}
    (hp : HasExactPeriod f β p) {i j : ℕ} (hi : i < p) (hj : j < p)
    (heq : f^[i] β = f^[j] β) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi heq.symm (Nat.le_of_not_ge hij)).symm
  by_contra hne
  have hlt : i < j := lt_of_le_of_ne hij hne
  have h1 : f^[p - i] (f^[i] β) = f^[p - i] (f^[j] β) := congrArg (f^[p - i]) heq
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hi), hp.2.1] at h1
  have hadd : p - i + j = (j - i) + p := by omega
  rw [← Function.iterate_add_apply, hadd, Function.iterate_add_apply, hp.2.1] at h1
  exact hp.2.2 (j - i) (by omega) (by omega) h1.symm

private lemma cycle_map_mem {α : Type*} {f : α → α} {β : α} {p : ℕ}
    (hp : HasExactPeriod f β p) {y : α} (hy : y ∈ periodicCycle f β p) :
    f y ∈ periodicCycle f β p := by
  rcases hy with ⟨j, hj, rfl⟩
  by_cases hj1 : j + 1 < p
  · exact ⟨j + 1, hj1, Function.iterate_succ_apply' f j β⟩
  · have hjeq : j + 1 = p := by omega
    refine ⟨0, hp.1, ?_⟩
    calc f^[0] β = β := rfl
      _ = f^[p] β := hp.2.1.symm
      _ = f^[j + 1] β := by rw [hjeq]
      _ = f (f^[j] β) := Function.iterate_succ_apply' f j β

private lemma cycle_iter_mem {α : Type*} {f : α → α} {β : α} {p : ℕ}
    (hp : HasExactPeriod f β p) (m : ℕ) {y : α} (hy : y ∈ periodicCycle f β p) :
    f^[m] y ∈ periodicCycle f β p := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact cycle_map_mem hp ih

private lemma cycle_preimage_unique {α : Type*} {f : α → α} {β : α} {p : ℕ}
    (hp : HasExactPeriod f β p) {y : α} (hy : y ∈ periodicCycle f β p)
    {k : ℕ} (hk : k < p) (hfy : f y = f^[k] β) :
    y = if k = 0 then f^[p - 1] β else f^[k - 1] β := by
  rcases hy with ⟨j, hj, rfl⟩
  rw [← Function.iterate_succ_apply' f j β] at hfy
  by_cases hj1 : j + 1 < p
  · have heq := cycle_inj hp hj1 hk hfy
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    have : j = k - 1 := by omega
    rw [this]
  · have hjeq : j + 1 = p := by omega
    change f^[j + 1] β = f^[k] β at hfy
    rw [hjeq, hp.2.1] at hfy
    have hk0 : k = 0 := (cycle_inj hp hp.1 hk hfy).symm
    simp only [hk0, ↓reduceIte]
    have : j = p - 1 := by omega
    rw [this]

private lemma nonperiodic_nonexceptional {α : Type*} {f : α → α}
    (hsurj : Function.Surjective f) {a : α}
    (hnp : ∀ m, 0 < m → f^[m] a ≠ a) : IsNonExceptional f a := by
  let seq : ℕ → α := Nat.rec a (fun _ cur => (hsurj cur).choose)
  have hstep : ∀ n, f (seq (n + 1)) = seq n := fun n => (hsurj (seq n)).choose_spec
  have hiter : ∀ n, f^[n] (seq n) = a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply, hstep n]
        exact ih
  have hinj : Function.Injective seq := by
    intro i j hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hne))
    have h1 : f^[j - i] a = a := by
      have hi_eq : f^[i] (seq j) = a := by rw [← hij]; exact hiter i
      calc f^[j - i] a = f^[j - i] (f^[i] (seq j)) := by rw [hi_eq]
        _ = f^[j - i + i] (seq j) := (Function.iterate_add_apply f (j - i) i (seq j)).symm
        _ = f^[j] (seq j) := by rw [Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        _ = a := hiter j
    exact hnp (j - i) (by omega) h1
  intro hfin
  have hsub : Set.range seq ⊆ backwardOrbit f a := by
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, hiter n⟩
  exact Set.infinite_range_of_injective hinj (hfin.subset hsub)

theorem lem_depth5_periodic_off_cycle {α : Type*} (f : α → α)
    (hsurj : Function.Surjective f) (hrh : AtMostTwoSingletonFibers f)
    (β : α) (hβ : IsNonExceptional f β) {p : ℕ} (hp : HasExactPeriod f β p) :
    ∃ (r : ℕ) (a θ₁ θ₂ θ₃ : α),
      1 ≤ r ∧ r ≤ 3 ∧ r ≤ p ∧
      f^[r] a = β ∧ a ∉ periodicCycle f β p ∧ (∀ m < r, f^[m] a ≠ β) ∧
      θ₁ ≠ θ₂ ∧ θ₁ ≠ θ₃ ∧ θ₂ ≠ θ₃ ∧
      f^[5] θ₁ = a ∧ f^[5] θ₂ = a ∧ f^[5] θ₃ = a ∧
      θ₁ ∉ periodicCycle f β p ∧ θ₂ ∉ periodicCycle f β p ∧ θ₃ ∉ periodicCycle f β p ∧
      (∀ m < r + 5, f^[m] θ₁ ≠ β ∧ f^[m] θ₂ ≠ β ∧ f^[m] θ₃ ≠ β) := by
  have hβ_cyc : β ∈ periodicCycle f β p := ⟨0, hp.1, rfl⟩
  have hbranch : ∃ (r : ℕ) (a : α),
      1 ≤ r ∧ r ≤ 3 ∧ r ≤ p ∧
      f^[r] a = β ∧ a ∉ periodicCycle f β p ∧ f a ∈ periodicCycle f β p ∧
      (∀ m < r, f^[m] a ≠ β) := by
    by_cases h1 : ∃ a, f a = β ∧ a ∉ periodicCycle f β p
    · rcases h1 with ⟨a, hfa, ha_nc⟩
      refine ⟨1, a, by omega, by omega, hp.1, by simpa using hfa, ha_nc, ?_, ?_⟩
      · rw [hfa]; exact hβ_cyc
      · intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        intro h
        exact ha_nc (h ▸ hβ_cyc)
    · push Not at h1
      have hfib0 : (f ⁻¹' {β}).Subsingleton := by
        intro x hx y hy
        have hx' := cycle_preimage_unique hp (h1 x hx) hp.1 (by simpa using hx)
        have hy' := cycle_preimage_unique hp (h1 y hy) hp.1 (by simpa using hy)
        rw [hx', hy']
      have hp2 : 2 ≤ p := by
        by_contra hlt
        have hp_pos := hp.1
        have hp1 : p = 1 := by omega
        apply not_finite_preimage_closed hsurj hβ 0 {β} (Set.finite_singleton β)
        · intro x hx; simpa [preimageSet] using hx
        · intro x hx
          have hx' := cycle_preimage_unique hp (h1 x hx) hp.1 (by simpa using hx)
          simp only [↓reduceIte, hp1, Nat.sub_self, Function.iterate_zero_apply] at hx'
          exact hx'
      by_cases h2 : ∃ a, f a = f^[p - 1] β ∧ a ∉ periodicCycle f β p
      · rcases h2 with ⟨a, hfa, ha_nc⟩
        refine ⟨2, a, by omega, by omega, hp2, ?_, ha_nc, ?_, ?_⟩
        · rw [Function.iterate_succ_apply, Function.iterate_one, hfa,
              ← Function.iterate_succ_apply' f (p - 1) β]
          show f^[p - 1 + 1] β = β
          rw [Nat.sub_add_cancel hp.1, hp.2.1]
        · rw [hfa]; exact ⟨p - 1, by omega, rfl⟩
        · intro m hm
          rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
          · intro h; exact ha_nc (h ▸ hβ_cyc)
          · rw [Function.iterate_one, hfa]
            exact hp.2.2 (p - 1) (by omega) (by omega)
      · push Not at h2
        have hfib1 : (f ⁻¹' {f^[p - 1] β}).Subsingleton := by
          intro x hx y hy
          have hx' := cycle_preimage_unique hp (h2 x hx) (by omega) (Set.mem_preimage.mp hx)
          have hy' := cycle_preimage_unique hp (h2 y hy) (by omega) (Set.mem_preimage.mp hy)
          rw [hx', hy']
        have hp3 : 3 ≤ p := by
          by_contra hlt
          have hp2eq : p = 2 := by omega
          apply not_finite_preimage_closed hsurj hβ 0 {β, f β} ((Set.finite_singleton (f β)).insert β)
          · intro x hx; left; simpa [preimageSet] using hx
          · intro x hx
            rcases hx with hx | hx
            · right
              have hx' := cycle_preimage_unique hp (h1 x hx) hp.1 (by simpa using hx)
              simp only [↓reduceIte, hp2eq, Nat.reduceSub, Function.iterate_one] at hx'
              exact hx'
            · left
              have hx_mem : f x = f^[p - 1] β := by
                rw [hp2eq]; simpa using hx
              have hx' := cycle_preimage_unique hp (h2 x hx_mem) (by omega) hx_mem
              rw [hp2eq] at hx'
              simpa using hx'
        have h3 : ∃ a, f a = f^[p - 2] β ∧ a ∉ periodicCycle f β p := by
          by_contra hno3
          push Not at hno3
          have hfib2 : (f ⁻¹' {f^[p - 2] β}).Subsingleton := by
            intro x hx y hy
            have hx' := cycle_preimage_unique hp (hno3 x hx) (by omega) (Set.mem_preimage.mp hx)
            have hy' := cycle_preimage_unique hp (hno3 y hy) (by omega) (Set.mem_preimage.mp hy)
            rw [hx', hy']
          rcases hrh β (f^[p - 1] β) (f^[p - 2] β) hfib0 hfib1 hfib2 with h | h | h
          · exact hp.2.2 (p - 1) (by omega) (by omega) h.symm
          · exact hp.2.2 (p - 2) (by omega) (by omega) h.symm
          · have := cycle_inj hp (by omega) (by omega) h
            omega
        rcases h3 with ⟨a, hfa, ha_nc⟩
        refine ⟨3, a, by omega, by omega, hp3, ?_, ha_nc, ?_, ?_⟩
        · have h3eq : f^[3] a = f^[2] (f a) := Function.iterate_succ_apply f 2 a
          rw [h3eq, hfa, ← Function.iterate_add_apply,
              show 2 + (p - 2) = p by omega, hp.2.1]
        · rw [hfa]; exact ⟨p - 2, by omega, rfl⟩
        · intro m hm
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
          · intro h; exact ha_nc (h ▸ hβ_cyc)
          · rw [Function.iterate_one, hfa]
            exact hp.2.2 (p - 2) (by omega) (by omega)
          · rw [Function.iterate_succ_apply, Function.iterate_one, hfa,
                ← Function.iterate_succ_apply' f (p - 2) β]
            show f^[p - 2 + 1] β ≠ β
            rw [show p - 2 + 1 = p - 1 by omega]
            exact hp.2.2 (p - 1) (by omega) (by omega)
  rcases hbranch with ⟨r, a, hr1, hr3, hrp, hfra, ha_nc, hfa_cyc, ha_avoid⟩
  have ha_nonexc : IsNonExceptional f a := by
    apply nonperiodic_nonexceptional hsurj
    intro m hm hma
    have hmem : f^[m] a ∈ periodicCycle f β p := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      rw [hm1, Function.iterate_succ_apply]
      exact cycle_iter_mem hp (m - 1) hfa_cyc
    rw [hma] at hmem
    exact ha_nc hmem
  rcases lem_depth5_three_preimages f hsurj hrh a ha_nonexc with
    ⟨θ₁, θ₂, θ₃, h12, h13, h23, hθ1, hθ2, hθ3⟩
  have hθ_nc : ∀ θ, f^[5] θ = a → θ ∉ periodicCycle f β p := by
    intro θ hθ hmem
    exact ha_nc (hθ ▸ cycle_iter_mem hp 5 hmem)
  have hθ_avoid : ∀ θ, f^[5] θ = a → ∀ m < r + 5, f^[m] θ ≠ β := by
    intro θ hθ m hm hEq
    by_cases hm5 : m ≤ 5
    · have hmem : a ∈ periodicCycle f β p := by
        have : 5 = (5 - m) + m := by omega
        rw [← hθ, this, Function.iterate_add_apply, hEq]
        exact cycle_iter_mem hp (5 - m) hβ_cyc
      exact ha_nc hmem
    · have hadd : m = (m - 5) + 5 := by omega
      rw [hadd, Function.iterate_add_apply, hθ] at hEq
      exact ha_avoid (m - 5) (by omega) hEq
  refine ⟨r, a, θ₁, θ₂, θ₃, hr1, hr3, hrp, hfra, ha_nc, ha_avoid,
    h12, h13, h23, hθ1, hθ2, hθ3,
    hθ_nc θ₁ hθ1, hθ_nc θ₂ hθ2, hθ_nc θ₃ hθ3, ?_⟩
  intro m hm
  exact ⟨hθ_avoid θ₁ hθ1 m hm, hθ_avoid θ₂ hθ2 m hm, hθ_avoid θ₃ hθ3 m hm⟩

end DynSUnits.TrackB
