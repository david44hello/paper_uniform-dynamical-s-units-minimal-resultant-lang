/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DynSUnits.Defs.Core
public import DynSUnits.Defs.Inputs

@[expose] public section

/-!
# Non-Vacuity Witnesses for All Explicit Input Interfaces

Proves that every explicit interface structure in `DynSUnits.Defs.Inputs` is inhabited
(toy consistency witnesses), ensuring no statement in `DynSUnits.Paper.Statements` is
vacuously true by empty domain.
-/

namespace DynSUnits.TrackA

/-! ### Helper surjective 2-to-1 map on `ℤ` with infinite backward orbit at `0` -/

private def halfZ (n : ℤ) : ℤ := n / 2

private lemma halfZ_surj : Function.Surjective halfZ := fun y =>
  ⟨2 * y, by dsimp [halfZ]; omega⟩

private lemma halfZ_no_singleton_fibers : AtMostTwoSingletonFibers halfZ := by
  intro w₁ _ _ h₁ _ _
  exfalso
  have hmem1 : 2 * w₁ ∈ halfZ ⁻¹' {w₁} := by
    show halfZ (2 * w₁) = w₁; dsimp [halfZ]; omega
  have hmem2 : 2 * w₁ + 1 ∈ halfZ ⁻¹' {w₁} := by
    show halfZ (2 * w₁ + 1) = w₁; dsimp [halfZ]; omega
  have heq := h₁ hmem1 hmem2
  omega

private lemma halfZ_iter_pow2_sub_one : ∀ m : ℕ, halfZ^[m] ((2 : ℤ) ^ m - 1) = 0
  | 0 => by simp
  | m + 1 => by
      rw [Function.iterate_succ_apply]
      have hstep : halfZ ((2 : ℤ) ^ (m + 1) - 1) = (2 : ℤ) ^ m - 1 := by
        dsimp [halfZ]
        rw [pow_succ]
        omega
      rw [hstep]
      exact halfZ_iter_pow2_sub_one m

private lemma halfZ_zero_nonexc : IsNonExceptional halfZ 0 := by
  intro hfin
  have hsub : Set.range (fun m : ℕ => (2 : ℤ) ^ m - 1) ⊆ backwardOrbit halfZ 0 := by
    rintro z ⟨m, rfl⟩
    exact Set.mem_iUnion.mpr ⟨m, halfZ_iter_pow2_sub_one m⟩
  have hfin_range : (Set.range (fun m : ℕ => (2 : ℤ) ^ m - 1)).Finite := hfin.subset hsub
  have hinj : Function.Injective (fun m : ℕ => (2 : ℤ) ^ m - 1) := by
    intro a b hab
    have hpow : (2 : ℤ) ^ a = (2 : ℤ) ^ b := by linarith
    have hpowN : (2 : ℕ) ^ a = (2 : ℕ) ^ b := by exact_mod_cast hpow
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) hpowN
  exact Set.infinite_range_of_injective hinj hfin_range

private lemma halfZ_iter_zero : ∀ n : ℕ, halfZ^[n] 0 = 0
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      have : halfZ 0 = 0 := by decide
      rw [this]
      exact halfZ_iter_zero n

/-! ### All 8 non-vacuity witnesses -/

theorem nv_vojta1D_proved : Nonempty (Vojta1DHyp Unit Unit) := by
  refine ⟨{
    h := fun _ => 0
    N1 := fun _ _ => 0
    dField := fun _ => 0
    degQ := fun _ => 0
    inField := fun _ _ => True
    ne01 := fun _ => True
    C_3mk := fun _ _ => 1
    C_3mk_pos := fun _ _ _ => le_refl 1
    vojta_3mk := fun _ η _ hη _ _ _ _ _ => by
      have hη' : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
      nlinarith
  }⟩

theorem nv_vojtaProduct_proved : Nonempty (VojtaProductHyp ℚ) := by
  refine ⟨{
    hE := fun _ => 0
    dE0 := fun _ => 0
    N1_E0 := fun _ => 0
    dE := 0
    N1_E := fun _ => 0
    tupleDeg := fun _ => 1
    Delta := fun _ _ => 0
    C_V0 := fun _ _ => 1
    C_V0_pos := fun _ _ => le_refl 1
    Z_poly := fun _ _ => 1
    Z_poly_ne_zero := fun _ _ => one_ne_zero
    Z_poly_deg := fun _ _ => by simp
    vojta_prod_base := fun _ _ _ _ _ _ _ _ => by norm_num
    field_enlarge_mono := fun _ _ => by norm_num
  }⟩

theorem nv_rationalMapModel_proved : Nonempty (RationalMapModel Unit ℚ) := by
  let V : VojtaProductHyp ℚ := {
    hE := fun _ => 0
    dE0 := fun _ => 0
    N1_E0 := fun _ => 0
    dE := 0
    N1_E := fun _ => 0
    tupleDeg := fun _ => 1
    Delta := fun _ _ => 0
    C_V0 := fun _ _ => 1
    C_V0_pos := fun _ _ => le_refl 1
    Z_poly := fun _ _ => 1
    Z_poly_ne_zero := fun _ _ => one_ne_zero
    Z_poly_deg := fun _ _ => by simp
    vojta_prod_base := fun _ _ _ _ _ _ _ _ => by norm_num
    field_enlarge_mono := fun _ _ => by norm_num
  }
  refine ⟨{
    d := 2
    hd := le_refl 2
    D := 1
    hD := le_refl 1
    degK := 1
    hdegK_pos := le_refl 1
    hdegK_le := le_refl 1
    f := id
    h := fun _ => 0
    h_nonneg := fun _ => le_refl 0
    h_hat := fun _ => 0
    h_hat_nonneg := fun _ => le_refl 0
    h_hat_fun := fun _ => by norm_num
    h_hat_zero_iff_preper := fun P => by
      constructor
      · intro _
        have : forwardOrbit (id : Unit → Unit) P ⊆ Set.univ := Set.subset_univ _
        exact Set.finite_univ.subset this
      · intro _; rfl
    M := 1
    hM_ge_one := le_refl 1
    height_comp := fun _ => by
      simp only [sub_self, abs_zero, mul_one]
      positivity
    h_mod := 0
    logNormR := 0
    C_mod := 1
    hC_mod_ge_one := le_refl 1
    moduli_comp := by norm_num
    min_res_bound := by
      simp only [zero_div, mul_one]
      positivity
    vojta := V
    tupleDeg_le := fun _ => le_refl 1
    cr := fun _ _ _ _ => 2
    cr_ne01 := fun _ _ _ _ _ _ _ _ _ _ => by norm_num
    cr_inj := fun _ _ _ P₁ P₂ _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim P₁ P₂
    cr_height := fun A B _ _ hAB => (hAB (Subsingleton.elim A B)).elim
    Ng_pair := fun _ _ => 0
    Ng_pair_nonneg := fun _ _ => le_refl 0
    Ng_pair_symm := fun _ _ => rfl
    Ng_val := fun _ => 0
    Ng_val_nonneg := fun _ => le_refl 0
    Ng_cr_le := fun _ _ _ _ _ _ _ _ _ _ => by norm_num
    badBudget := 0
    badBudget_le := by
      simp only [mul_one]
      positivity
    disc_bound := by
      change (0 : ℝ) ≤ (C_star 2 1 : ℝ) * 1
      positivity
    joint_trunc_le_bad := fun _ _ => by
      change (0 : ℝ) - Finset.univ.sum (fun _ => (0 : ℝ)) ≤ 0
      simp
    interp_bound := fun T hT => by
      exfalso
      have hcard : T.card ≤ 1 := by
        calc T.card ≤ (Finset.univ : Finset Unit).card := Finset.card_le_univ T
          _ = 1 := by decide
      have hk : k_param 2 = 5 := by decide
      omega
    det_bound := fun ℓ U hℓ hU => by
      exfalso
      have hcard : U.card ≤ 1 := by
        calc U.card ≤ (Finset.univ : Finset Unit).card := Finset.card_le_univ U
          _ = 1 := by decide
      have hpow : 2 ≤ 2 ^ ℓ := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ
      omega
    northcott_count := fun T CV0 _ => by
      have hcard : T.card ≤ 1 := by
        calc T.card ≤ (Finset.univ : Finset Unit).card := Finset.card_le_univ T
          _ = 1 := by decide
      omega
  }⟩

theorem nv_boundedDegreeUnion_proved : Nonempty (BoundedDegreeUnionModel Unit) := by
  refine ⟨{
    d := 2
    hd := le_refl 2
    D := 1
    e := 1
    Be := 1
    f := id
    h_hat := fun _ => 0
    M_ext := fun _ => 1
    qualifying := {()}
    qual_bound := fun _ _ => by
      unfold kappa_eff c_d a_param A_d k_param factProd
      positivity
    dl_over_KP := fun P _ hwand => by
      exfalso
      apply hwand
      exact Set.finite_univ.subset (Set.subset_univ _)
    orbit_le_Be := fun P _ _ => ⟨1, 0, by omega, le_refl 1, rfl⟩
    root_count_le := fun i j _ _ => by
      have hcard : ({()} : Finset Unit).card = 1 := by simp
      calc (({()} : Finset Unit).filter fun P => id^[i] P = id^[j] P).card
          ≤ ({()} : Finset Unit).card := Finset.card_filter_le _ _
        _ = 1 := hcard
        _ ≤ 2 ^ i + 2 ^ j := by
          have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
          exact le_trans this (Nat.le_add_left _ _)
  }⟩

theorem nv_ellipticLattes_proved : Nonempty (EllipticLattesModel Unit Unit) := by
  refine ⟨{
    D := 1
    hD := le_refl 1
    degK := 1
    hdegK_pos := le_refl 1
    hdegK_le := le_refl 1
    B4 := 1
    f := id
    xCoord := id
    isTorsion := fun _ => True
    torsion_preper := fun P => by
      constructor
      · intro _; exact Set.finite_univ.subset (Set.subset_univ _)
      · intro _; trivial
    xCoord_two_to_one := fun S y => by
      calc (S.filter fun P => id P = y).card
          ≤ S.card := Finset.card_filter_le _ _
        _ ≤ (Finset.univ : Finset Unit).card := Finset.card_le_univ S
        _ = 1 := by decide
        _ ≤ 2 := by omega
    preper_bound := fun T _ => by
      calc T.card ≤ (Finset.univ : Finset Unit).card := Finset.card_le_univ T
        _ = 1 := by decide
    h_hat_E := fun _ => 0
    h_hat_f := fun _ => 0
    M := 1
    hM_ge_one := le_refl 1
    h_hat_rel := fun _ => by norm_num
    dl_bound := fun _ hnt => (hnt trivial).elim
    h_j := 0
    logNormD := 0
    C_j := 1
    hC_j_pos := by norm_num
    C_disc := 1
    hC_disc_pos := by norm_num
    h_j_le := fun _ hnt => (hnt trivial).elim
    disc_le := fun _ hnt => (hnt trivial).elim
  }⟩

theorem nv_cosetOrbit_proved : Nonempty (CosetOrbitModel ℤ Unit Unit Unit Unit) := by
  obtain ⟨V1⟩ := nv_vojta1D_proved
  refine ⟨{
    d := 2
    hd := le_refl 2
    t := 1
    ht := le_refl 1
    D := 1
    hD := le_refl 1
    B_preper := 1
    r := 0
    f := halfZ
    hf_surj := halfZ_surj
    hf_rh := halfZ_no_singleton_fibers
    β := 0
    hβ_nonexc := halfZ_zero_nonexc
    u := 1
    hu_pos := by norm_num
    A := 2
    hA_ge_two := by norm_num
    hAu_ge_one := by norm_num
    B := 0
    hB_nonneg := le_refl 0
    hitIndices := ∅
    earlyMatrixData := fun hk => by
      simp at hk
    vojta1D := V1
    C1 := 1
    hC1_ge_one := le_refl 1
    C2 := 1
    hC2_ge_one := le_refl 1
    nu := fun _ => 0
    hnu_nonneg := fun _ => le_refl 0
    ordQ := fun _ _ => 0
    suppPlaces := fun _ => ∅
    hsupp_mem := fun _ _ => by simp
    late_vojta_data := fun _ _ _ _ _ _ _ _ _ _ hn => by simp at hn
    val_rank_bound := fun L ns _ hns _ => by
      cases L with
      | zero => omega
      | succ k =>
          have := hns ⟨0, Nat.succ_pos k⟩
          simp at this
  }⟩

theorem nv_sIntegral1D_proved : Nonempty (SIntegral1DModel ℤ Unit Unit Unit) := by
  obtain ⟨V1⟩ := nv_vojta1D_proved
  refine ⟨{
    d := 2
    hd := le_refl 2
    D := 1
    hD := le_refl 1
    D5 := 1 * 2 ^ 15
    hD5_eq := rfl
    f := halfZ
    hf_surj := halfZ_surj
    hf_rh := halfZ_no_singleton_fibers
    β := 0
    hβ_nonexc := halfZ_zero_nonexc
    h_coeff := 0
    hh_coeff_nonneg := le_refl 0
    u := 1
    hu_pos := by norm_num
    B := 0
    hB_nonneg := le_refl 0
    S_card := 1
    hS_pos := le_refl 1
    sIntIndices := ∅
    vojta1D := V1
    early_prox_ineq := fun hk => by simp at hk
    C6 := 0
    hC6_nonneg := le_refl 0
    nu := fun _ => 0
    hnu_nonneg := fun _ => le_refl 0
    contactPlaces := fun _ => ∅
    S_places_E := ∅
    hS_places_card := by simp
    hcontact_sub_S := fun _ _ => Finset.Subset.refl _
    late_vojta_data := fun _ _ _ _ _ _ _ _ _ _ hn => by simp at hn
  }⟩

theorem nv_ppdModel_proved : Nonempty (PPDModel ℤ Unit Unit Unit Unit) := by
  obtain ⟨V1⟩ := nv_vojta1D_proved
  refine ⟨{
    d := 2
    hd := le_refl 2
    D := 1
    hD := le_refl 1
    B_eff := 1
    f := halfZ
    hf_surj := halfZ_surj
    hf_rh := halfZ_no_singleton_fibers
    x := 0
    β := 0
    hβ_nonexc := halfZ_zero_nonexc
    u := 1
    hu_pos := by norm_num
    vojta1D := V1
    nu := fun _ => 0
    hnu_nonneg := fun _ => le_refl 0
    isGoodE := fun _ => True
    congE := fun _ _ _ => True
    congE_refl := fun _ _ => trivial
    congE_symm := fun _ _ _ _ => trivial
    congE_trans := fun _ _ _ _ _ _ => trivial
    congE_map := fun _ _ _ _ _ => trivial
    isGoodK := fun _ => True
    congK := fun _ _ _ => True
    descend := id
    descend_good := fun _ h => h
    descend_cong := fun _ _ => Iff.rfl
    C11 := 1
    hC11_pos := by norm_num
    C10 := fun _ => 0
    hC10_nonneg := fun _ => le_refl 0
    case1_places := fun _ _ => ∅
    case1_good_and_sep := fun _ _ _ hw => by simp at hw
    case1_vojta_data := fun _ _ _ _ _ _ _ _ _ _ _ n _ _ hne => by
      exact (hne (halfZ_iter_zero n)).elim
    case1_old_ub := fun g n S_old _ _ hS => by
      have hSempty : S_old = ∅ := by
        ext w
        simp only [Finset.notMem_empty, iff_false]
        intro hw
        have := (hS w hw).1
        simp at this
      rw [hSempty, Finset.sum_empty]
      have : (0 : ℝ) < (2 : ℝ) - 1 := by norm_num
      positivity
    period_bound := fun p hp => by
      rcases hp with ⟨hp_pos, _, hmin⟩
      by_contra hgt
      have h1lt : 1 < p := by omega
      exact hmin 1 (by omega) h1lt (halfZ_iter_zero 1)
    C14 := 0
    hC14_nonneg := le_refl 0
    case2_data := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n _ hne => by
      exact (hne (halfZ_iter_zero n)).elim
  }⟩

end DynSUnits.TrackA
