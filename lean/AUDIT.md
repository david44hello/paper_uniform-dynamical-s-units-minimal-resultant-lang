# Kernel axiom audit

Lean reported dependencies for 38 distinct declarations in 38 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `DynSUnits.lem_depth5_periodic_off_cycle` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.lem_depth5_three_preimages` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.lem_lattes_algebraic_identities` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.lem_mobius_infinite_order` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.lem_mvpoly_grid_nonvanishing` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.lem_plucker_proximity` | 9 | `Quot.sound`, `propext` |
| `DynSUnits.lem_prop_det_telescoping` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.lem_prop_interp_k_smallest` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.lem_sign_cancellation` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.lem_upper_triangular_rank` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.nv_boundedDegreeUnion` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.nv_cosetOrbit` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.nv_ellipticLattes` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.nv_ppdModel` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.nv_rationalMapModel` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.nv_sIntegral1D` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.nv_vojta1D` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.nv_vojtaProduct` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.prop_6_3_skew_rigidity` | 29 | `Quot.sound`, `propext` |
| `DynSUnits.prop_7_2_early_hits` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.prop_7_3_late_hits` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.rem_coset_sharpness` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.rem_skew_sharpness` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_1_coset_hits` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_1_s_unit_cor` | 36 | `Quot.sound`, `propext` |
| `DynSUnits.thm_1_2_part1_normalized` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_2_part1_s_integral_1D` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_2_part2_ppd` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_3_preper` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_3_small_points` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_4_part1_dynamical_lang` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_4_part2_bounded_degree_union` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_4_part3_lattes` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_5_part1_split` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_5_part2_skew_step` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_5_part3_tri_aff_step` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_1_5_part3_tri_proj` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `DynSUnits.thm_probabilistic_row_sparsification` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
