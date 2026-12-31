module
import CubicTSP
import Challenge

/-!
# Axiom & Clean-Build Audit for `CubicTSP`

Run via `lake build && lake env lean Audit.lean`.
Verifies that all 327 declarations listed below across the unified `CubicTSP` package and
`CubicTSP.Challenge` (including the unconditional resolution of
`Target_CubicUniformTourCoverEightNinths` and the strict `4/3 - 1/15360` Metric TSP theorem)
depend only on standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx` and zero custom axioms.
-/

-- 1. Multigraph foundations
#print axioms CubicTSP.Multigraph.handshake_real
#print axioms CubicTSP.Multigraph.simple_of_cubic_3ec
#print axioms CubicTSP.Multigraph.κ_eq_cPlus_add_isoCount
#print axioms CubicTSP.Multigraph.connectedSubgraph_iff_cut_nonempty
#print axioms CubicTSP.Multigraph.even_cut_of_evenSubgraph
#print axioms CubicTSP.Multigraph.tourBounded_of_even_and_completion
#print axioms CubicTSP.Multigraph.quotient_kEdgeConnected
#print axioms CubicTSP.Multigraph.cPlus_proj_le

-- 2. Binary cycle space, parity routing, exact cardinality, isolation, fairness, quotient uniformity
#print axioms CubicTSP.Multigraph.exists_TJoin_of_even
#print axioms CubicTSP.Multigraph.card_joinSet_eq_card_cycleSpace
#print axioms CubicTSP.Multigraph.card_cycleSpaceIn_mul_pow
#print axioms CubicTSP.Multigraph.card_cycleSpace_mul_pow
#print axioms CubicTSP.Multigraph.card_iso_mul_pow
#print axioms CubicTSP.Multigraph.card_iso_bound
#print axioms CubicTSP.Multigraph.nonBridge_fairness
#print axioms CubicTSP.Multigraph.uniform_edge_marginal_eq_half
#print axioms CubicTSP.Multigraph.exists_lift_of_connectedParts
#print axioms CubicTSP.Multigraph.card_proj_fiber_eq
#print axioms CubicTSP.Multigraph.uniform_proj_avg

-- 3. Blackboard Cap Identity (Lemma 7.1)
#print axioms CubicTSP.Multigraph.reach_deleteCap_iff_of_deg_two
#print axioms CubicTSP.Multigraph.cap_gluing_identity
#print axioms CubicTSP.Multigraph.cap_gluing_expectation_iff

-- 4. Kruskal completion & Hahn-Banach convex separation (Proposition 2.6)
#print axioms CubicTSP.Multigraph.exists_kruskal_completion
#print axioms CubicTSP.Multigraph.exists_tourBounded_price_le
#print axioms CubicTSP.Multigraph.price_test_to_joint_tour_law
#print axioms CubicTSP.Multigraph.joint_tour_law_of_partition_bound

-- 5. Cubic expansion (Lemma 3.3)
#print axioms CubicTSP.Multigraph.cut_submodular
#print axioms CubicTSP.Multigraph.exists_splitVertex_threeEdgeConnected
#print axioms CubicTSP.Multigraph.exists_cubic_expansion_fin
#print axioms CubicTSP.Multigraph.exists_cubic_expansion

-- 6. Lemma C0 (Lemma 3.2) & unconditional Cubic 11/8 - 3/(4n) (Theorem 3.1) & Quartic 11/8
#print axioms CubicTSP.Multigraph.satisfiesC0_iff_avg
#print axioms CubicTSP.Multigraph.satisfiesC0_of_card_eq_two
#print axioms CubicTSP.Multigraph.theta3_satisfiesC0
#print axioms CubicTSP.Multigraph.satisfiesC0_of_card_eq_four
#print axioms CubicTSP.Multigraph.K4_satisfiesC0
#print axioms CubicTSP.Multigraph.cPlus_three_cut_pointwise
#print axioms CubicTSP.Multigraph.cPlus_three_cut_splice
#print axioms CubicTSP.Multigraph.satisfiesC0_of_proper_three_cut
#print axioms CubicTSP.Multigraph.satisfiesC0_of_proper_four_cut
#print axioms CubicTSP.Multigraph.satisfiesC0_of_short_cycle
#print axioms CubicTSP.Multigraph.satisfiesC0_of_long_girth
#print axioms CubicTSP.Multigraph.cubic_C0_universal
#print axioms CubicTSP.Multigraph.satisfiesC0_of_cubic_3ec
#print axioms CubicTSP.Multigraph.cubic_eleven_eighths_of_C0
#print axioms CubicTSP.Multigraph.cubic_eleven_eighths_cost_of_C0
#print axioms CubicTSP.Multigraph.cubic_eleven_eighths_unconditional
#print axioms CubicTSP.Multigraph.cubic_eleven_eighths_cost_unconditional
#print axioms CubicTSP.Multigraph.quartic_eleven_eighths_of_Q0

-- 7. Four-Terminal Coset Domination & Two-Terminal Engine
#print axioms CubicTSP.Coset.Multigraph.exists_mem_cosetIn_iff
#print axioms CubicTSP.Coset.Multigraph.coset_card_eq
#print axioms CubicTSP.Coset.Multigraph.sum_Nout_le
#print axioms CubicTSP.Coset.Multigraph.two_block_peel
#print axioms CubicTSP.Coset.Multigraph.two_terminal_coset_domination
#print axioms CubicTSP.Coset.Multigraph.four_terminal_coset_domination
#print axioms CubicTSP.Coset.Multigraph.coset_domination_le_four
#print axioms CubicTSP.Coset.Multigraph.kappa_empty
#print axioms CubicTSP.Coset.Multigraph.digon_connected
#print axioms CubicTSP.Coset.Multigraph.digon_coset_cards

-- 8. Potts All-Integer-Moment Domination, Exact Rational Budget Ledger & Las Vegas MWU
#print axioms CubicTSP.Coset.Multigraph.potts_all_integer_moment_domination
#print axioms CubicTSP.Coset.Multigraph.potts_exact_difference_identity
#print axioms CubicTSP.Coset.Multigraph.cycle_space_containment_domination
#print axioms CubicTSP.Ledger.core_identities
#print axioms CubicTSP.Ledger.regression_witness_line246
#print axioms CubicTSP.Ledger.trigger_feasibility_and_marginals
#print axioms CubicTSP.Ledger.pure_group_credits_base_and_strict
#print axioms CubicTSP.Ledger.heavy_visit_loss_table
#print axioms CubicTSP.Ledger.heavy_residuals_base_and_strict
#print axioms CubicTSP.Ledger.heavy_residual_large_degree_all
#print axioms CubicTSP.Ledger.all_deg4_groups_base_and_strict
#print axioms CubicTSP.Ledger.rooted_child_block_base_and_strict
#print axioms CubicTSP.Ledger.component_loss_and_girth9
#print axioms CubicTSP.MWU.markov_acceptance_prob
#print axioms CubicTSP.MWU.mwu_rational_slack
#print axioms CubicTSP.MWU.mwu_simultaneous_bound

-- 9. All-Even-T Subcubic Coset Domination (Lemma 3.4)
#print axioms CubicTSP.Coset.Multigraph.cosetIn_empty_card_eq_two_pow_nullity
#print axioms CubicTSP.Coset.Multigraph.nullity_le_circuitsIn_card
#print axioms CubicTSP.Coset.Multigraph.circuitsIn_card_eq_nullity_of_subcubic
#print axioms CubicTSP.Coset.Multigraph.edge_marginal_half_of_even_cover
#print axioms CubicTSP.Coset.Multigraph.sum_card_coset_empty_le
#print axioms CubicTSP.Coset.Multigraph.subcubic_all_T_coset_gap_identity
#print axioms CubicTSP.Coset.Multigraph.subcubic_all_T_coset_domination
#print axioms CubicTSP.Coset.Multigraph.subcubic_all_T_coset_domination_with_card

-- 10. Path Transfer & Cap Identity (Lemma 5.1 & Lemma 7.1)
#print axioms CubicTSP.Coset.Multigraph.boundary_projEdges
#print axioms CubicTSP.Coset.Multigraph.cap_identity_quotient
#print axioms CubicTSP.Coset.Multigraph.cap_identity_exact
#print axioms CubicTSP.Coset.Multigraph.cap_identity_budget_equiv
#print axioms CubicTSP.Coset.Multigraph.merged_root_kappa_domination
#print axioms CubicTSP.Coset.Multigraph.merged_root_cost_transfer
#print axioms CubicTSP.Coset.Multigraph.quotient_projection_uniform
#print axioms CubicTSP.Coset.Multigraph.path_merged_root_transfer
#print axioms CubicTSP.Coset.Multigraph.path_merged_root_transfer_rat

-- 11. Uniform-Experiment Sharpness (Proposition 1.4) & C_{2k}^2 Marginal Obstruction (Proposition 6.4)
#print axioms CubicTSP.Sharpness.kappa_eq_isolated_add_nonemptyComps
#print axioms CubicTSP.Sharpness.card_le_nonemptyComps_of_not_reachable
#print axioms CubicTSP.Sharpness.kappa_sub_one_le_card_of_connected
#print axioms CubicTSP.Sharpness.prism_simple
#print axioms CubicTSP.Sharpness.prism_cubic
#print axioms CubicTSP.Sharpness.prism_connected
#print axioms CubicTSP.Sharpness.prism_three_edge_connected
#print axioms CubicTSP.Sharpness.prism_coset_card
#print axioms CubicTSP.Sharpness.prism_isolated_card
#print axioms CubicTSP.Sharpness.prism_ladder_comp_card
#print axioms CubicTSP.Sharpness.prism_expected_nonempty_comps_ge
#print axioms CubicTSP.Sharpness.prism_uniform_tour_sharpness
#print axioms CubicTSP.Sharpness.sq_simple
#print axioms CubicTSP.Sharpness.sq_four_regular
#print axioms CubicTSP.Sharpness.sq_connected
#print axioms CubicTSP.Sharpness.sq_coset_card
#print axioms CubicTSP.Sharpness.sq_isolated_card
#print axioms CubicTSP.Sharpness.sq_expected_nonempty_comps_ge
#print axioms CubicTSP.Sharpness.sq_uniform_tour_sharpness
#print axioms CubicTSP.Sharpness.good_pm_even_long_le_one
#print axioms CubicTSP.Sharpness.no_uniform_quarter_good_pm
#print axioms CubicTSP.Sharpness.no_uniform_quarter_good_pm_C10

-- 12. Matching-Complement Reduction & Exact 8/9 Padding (Section 1.1 & Proposition 1.6)
#print axioms CubicTSP.Reduction.mean_add_two_zero_prob_eq
#print axioms CubicTSP.Reduction.exact_alpha_padding_mult_le_two
#print axioms CubicTSP.Reduction.exact_eight_ninths_padding_mult_le_two
#print axioms CubicTSP.Reduction.weighted_handshaking
#print axioms CubicTSP.Reduction.vertex_potential_nonneg
#print axioms CubicTSP.Reduction.half_integral_cost_eq_two_sum_potential
#print axioms CubicTSP.Reduction.delete_perfect_matching_cubic
#print axioms CubicTSP.Reduction.liftMult_isTour
#print axioms CubicTSP.Reduction.even_atom_good_matching_gives_four_thirds
#print axioms CubicTSP.Reduction.even_atom_good_matching_gives_four_thirds_atom
#print axioms CubicTSP.Reduction.even_atom_good_matching_exact_padding_four_thirds
#print axioms CubicTSP.Reduction.odd_atom_root_slack_gives_four_thirds

-- 13. Block Gluing Across Three-Edge Cuts & Rooted Completion (Section 7)
#print axioms CubicTSP.BlockGluing.three_edge_connected_connected
#print axioms CubicTSP.BlockGluing.deleteVertex_connected_of_three_edge_connected_cubic
#print axioms CubicTSP.BlockGluing.proper_three_edge_cut_shore_ge_three
#print axioms CubicTSP.BlockGluing.proper_three_edge_cut_shore_connected
#print axioms CubicTSP.BlockGluing.leftBlock_card_lt
#print axioms CubicTSP.BlockGluing.rightBlock_card_lt
#print axioms CubicTSP.BlockGluing.leftBlock_regular
#print axioms CubicTSP.BlockGluing.rightBlock_regular
#print axioms CubicTSP.BlockGluing.leftBlock_three_edge_connected
#print axioms CubicTSP.BlockGluing.rightBlock_three_edge_connected
#print axioms CubicTSP.BlockGluing.proj_glueEdges_eq
#print axioms CubicTSP.BlockGluing.glueEdges_mem_coset_empty
#print axioms CubicTSP.BlockGluing.exists_blockTree
#print axioms CubicTSP.BlockGluing.star_marginal_half_iff_uniform_quarter
#print axioms CubicTSP.BlockGluing.glueDist_marginal_left
#print axioms CubicTSP.BlockGluing.glueDist_marginal_right
#print axioms CubicTSP.BlockGluing.glueDist_isEvenProbDist
#print axioms CubicTSP.BlockGluing.glueDist_hasUniformHalfMarginals
#print axioms CubicTSP.BlockGluing.cut_gluing_kappa_cases
#print axioms CubicTSP.BlockGluing.cut_gluing_kappa_nonempty
#print axioms CubicTSP.BlockGluing.cut_gluing_kappa_empty
#print axioms CubicTSP.BlockGluing.cut_gluing_ell_exact
#print axioms CubicTSP.BlockGluing.completionMult_isTour
#print axioms CubicTSP.BlockGluing.kruskalCompletion_disjoint
#print axioms CubicTSP.BlockGluing.kruskalCompletion_connected
#print axioms CubicTSP.BlockGluing.kruskal_threshold_count
#print axioms CubicTSP.BlockGluing.kruskal_price_bound
#print axioms CubicTSP.BlockGluing.price_bound_to_uniform_tour_cover
#print axioms CubicTSP.BlockGluing.exact_alpha_padding_mult_le_two_real
#print axioms CubicTSP.BlockGluing.rooted_block_kruskal_bounds
#print axioms CubicTSP.BlockGluing.block_gluing_price_bounds
#print axioms CubicTSP.BlockGluing.block_gluing_uniform_tour_cover
#print axioms CubicTSP.BlockGluing.block_gluing_exact_uniform_tour_cover
#print axioms CubicTSP.BlockGluing.block_gluing_uniform_tour_cover_eight_ninths
#print axioms CubicTSP.BlockGluing.block_gluing_uniform_tour_cover_strict_slack

-- 14. Small Base Cases, K_{2,3} Replacement, Edge Deletion & 3-Cut Splicing
#print axioms CubicTSP.Coset.triple_edge_C0
#print axioms CubicTSP.Coset.K4_C0
#print axioms CubicTSP.Coset.K33_C0
#print axioms CubicTSP.Coset.prism3_C0
#print axioms CubicTSP.Coset.K5_minus_edge_C
#print axioms CubicTSP.Coset.evenPortPatterns_orbit_counts
#print axioms CubicTSP.Coset.gadget_coset_cards
#print axioms CubicTSP.Coset.K23_vs_triangle_pointwise
#print axioms CubicTSP.Coset.K23_vs_triangle_excess
#print axioms CubicTSP.Coset.cubic_deletion_loss_table
#print axioms CubicTSP.Coset.Multigraph.sum_cPlusOut_le
#print axioms CubicTSP.Coset.Multigraph.edge_deletion_cPlus_bound
#print axioms CubicTSP.Coset.Multigraph.edge_deletion_C_bound
#print axioms CubicTSP.Coset.Multigraph.cPlus_three_cut_pointwise
#print axioms CubicTSP.Coset.Multigraph.three_cut_splice_cPlus
#print axioms CubicTSP.Coset.Multigraph.three_cut_splice_C
#print axioms CubicTSP.Coset.Multigraph.shores_connected_of_three_ec_three_cut
#print axioms CubicTSP.Coset.Multigraph.three_cut_splice_C_of_three_ec

-- 15. Quartic Atoms, Smoothing Lemma, Lovasz Splitting-Off & Theorem 1.2 (11/8 - 5/(8n))
#print axioms CubicTSP.Coset.Multigraph.quartic_atom_card_five_deleteEdge_cPlus
#print axioms CubicTSP.Coset.Multigraph.smoothing_lemma
#print axioms CubicTSP.Coset.Multigraph.suppressDeg2_cPlus_eq
#print axioms CubicTSP.Coset.Multigraph.K23_vs_K3_exterior_bound
#print axioms CubicTSP.Coset.Multigraph.exceptional_edge_replacement
#print axioms CubicTSP.Coset.Multigraph.quartic_atom_deleteEdge_cPlus_bound
#print axioms CubicTSP.Coset.Multigraph.quartic_atom_cPlus_bound
#print axioms CubicTSP.Coset.Multigraph.quartic_atom_C_bound
#print axioms CubicTSP.Coset.Multigraph.quartic_atom_deleteEdge_C_bound
#print axioms CubicTSP.Coset.Multigraph.exists_lift_of_connectedParts
#print axioms CubicTSP.Coset.Multigraph.card_proj_fiber_eq
#print axioms CubicTSP.Coset.Multigraph.sum_proj_eq
#print axioms CubicTSP.Coset.Multigraph.expect_proj_eq
#print axioms CubicTSP.Coset.Multigraph.cPlus_proj_le
#print axioms CubicTSP.Coset.Multigraph.C_quotient_le
#print axioms CubicTSP.Coset.Multigraph.card_cosetIn_mul_pow
#print axioms CubicTSP.Coset.Multigraph.card_coset_mul_pow
#print axioms CubicTSP.Coset.Multigraph.card_iso_mul_pow
#print axioms CubicTSP.Coset.Multigraph.deleted_comps_le_div
#print axioms CubicTSP.Coset.Multigraph.card_iso_bound
#print axioms CubicTSP.Coset.Multigraph.lovasz_splitting_off
#print axioms CubicTSP.Coset.Multigraph.quartic_quotient_C_bound
#print axioms CubicTSP.Coset.Multigraph.quartic_atom_uniform_partition_bound
#print axioms CubicTSP.Coset.Multigraph.quartic_atom_tour_cover_weight_bound

-- 16. Representation Bridge (`CubicTSP.Multigraph` <-> `CubicTSP.Coset.Multigraph`)
#print axioms CubicTSP.Multigraph.toCoset_connected_iff
#print axioms CubicTSP.Multigraph.toCoset_kappa_eq
#print axioms CubicTSP.Multigraph.toCoset_coset_eq
#print axioms CubicTSP.Multigraph.toCoset_isTour_iff
#print axioms CubicTSP.Multigraph.toCoset_partCost_eq
#print axioms CubicTSP.Multigraph.toCoset_cPlus_eq
#print axioms CubicTSP.Multigraph.toCoset_isQuarticAtom
#print axioms CubicTSP.Multigraph.four_terminal_coset_domination
#print axioms CubicTSP.Multigraph.potts_all_integer_moment_domination
#print axioms CubicTSP.Multigraph.subcubic_all_T_coset_domination
#print axioms CubicTSP.Multigraph.path_merged_root_transfer_core
#print axioms CubicTSP.Multigraph.exact_eight_ninths_padding_core
#print axioms CubicTSP.Multigraph.matching_complement_four_thirds_core
#print axioms CubicTSP.Multigraph.quartic_Q0_of_atom
#print axioms CubicTSP.Multigraph.quartic_eleven_eighths_unconditional
#print axioms CubicTSP.Multigraph.quartic_eleven_eighths_cost_unconditional

-- 17. Unconditional `8/9` & Strict-Slack `8/9 - 1/23040` Proof Modules
-- 17a. Shared definitions, prescribed 2-factors, and rooted block-tree gluing (Sections 7-8)
#print axioms CubicTSP.EightNinths.isTwoFactor_iff_compl_isPerfectMatching
#print axioms CubicTSP.EightNinths.TargetParam.val_ge_two_thirds
#print axioms CubicTSP.EightNinths.TargetParam.val_le_eight_ninths
#print axioms CubicTSP.EightNinths.exists_prescribed_factor
#print axioms CubicTSP.EightNinths.exists_square_merged_factor
#print axioms CubicTSP.EightNinths.quotient_no_forbidden_light_square
#print axioms CubicTSP.EightNinths.exists_rootedBlockTree
#print axioms CubicTSP.EightNinths.global_block_gluing_price_bounds
#print axioms CubicTSP.EightNinths.global_block_gluing_uniform_tour_cover
#print axioms CubicTSP.EightNinths.global_block_gluing_exact_uniform_tour_cover
#print axioms CubicTSP.EightNinths.splice_global_factor_on_tree
#print axioms CubicTSP.EightNinths.exists_spliced_global_factor_on_tree

-- 17b. Group-preserving cubic expansion and pure/petal group structure (Section 9.2)
#print axioms CubicTSP.GroupExpansion.exists_group_cubic_expansion
#print axioms CubicTSP.GroupExpansion.GroupCubicExpansion.card_Vstar_eq
#print axioms CubicTSP.GroupExpansion.GroupCubicExpansion.group_connected_and_bridgeless
#print axioms CubicTSP.GroupExpansion.GroupCubicExpansion.C_J_le_C_Bstar
#print axioms CubicTSP.GroupExpansion.quotient_threeEC
#print axioms CubicTSP.GroupExpansion.proj_factor_mem_coset_empty
#print axioms CubicTSP.GroupExpansion.light_factor_deg_two
#print axioms CubicTSP.GroupExpansion.light_fiber_card_one
#print axioms CubicTSP.GroupExpansion.group_union_cut_ge_five
#print axioms CubicTSP.GroupExpansion.group_quotient_fiveEC
#print axioms CubicTSP.GroupExpansion.single_group_cut_ge_five
#print axioms CubicTSP.GroupExpansion.pure_group_structure
#print axioms CubicTSP.GroupExpansion.petal_group_structure

-- 17c. Switch kernel, trail toggles, inherited switches, and master budget ledger (Sections 7.3-7.4, 9.3, 10)
#print axioms CubicTSP.EightNinths.local_heavy_trail_loss
#print axioms CubicTSP.EightNinths.local_heavy_trail_loss_s4_t5
#print axioms CubicTSP.EightNinths.local_heavy_trail_loss_s2_t_ge3
#print axioms CubicTSP.EightNinths.degree_four_return_nonneg
#print axioms CubicTSP.EightNinths.sole_deg4_single_trail_nonneg
#print axioms CubicTSP.EightNinths.minimal_block_two_vertex_connected
#print axioms CubicTSP.EightNinths.light_isolation_prob_given_cap_trace
#print axioms CubicTSP.EightNinths.inherited_switch_bound
#print axioms CubicTSP.EightNinths.inherited_switch_expected_charge_le
#print axioms CubicTSP.EightNinths.master_ledger_ineq
#print axioms CubicTSP.EightNinths.prop_pure_group_credit
#print axioms CubicTSP.EightNinths.prop_non_deg4_heavy_credit
#print axioms CubicTSP.EightNinths.prop_all_deg4_heavy_credit
#print axioms CubicTSP.EightNinths.partition_of_four_gain_bound
#print axioms CubicTSP.EightNinths.prop_groups_local
#print axioms CubicTSP.EightNinths.two_part_three_edge_ell_eq_two
#print axioms CubicTSP.EightNinths.root_p2_m3_bound
#print axioms CubicTSP.EightNinths.root_block_partition_bound
#print axioms CubicTSP.EightNinths.root_sole_group_credit_nonneg
#print axioms CubicTSP.EightNinths.cap_group_credit_gt_two_gamma
#print axioms CubicTSP.EightNinths.child_block_rooted_partition_bound
#print axioms CubicTSP.EightNinths.singleton_K4_child_check

-- 17d. Simultaneous deletions bound (Lemma 9.1)
#print axioms CubicTSP.SimultaneousDeletions.C_rat_le_of_cubic_3ec
#print axioms CubicTSP.SimultaneousDeletions.C_rat_le_of_deg3_threeEC
#print axioms CubicTSP.SimultaneousDeletions.single_circuit_random_deletion_loss
#print axioms CubicTSP.SimultaneousDeletions.exists_eligible_deletion_loss
#print axioms CubicTSP.SimultaneousDeletions.deleted_subgraph_deg3_threeEC
#print axioms CubicTSP.SimultaneousDeletions.simultaneous_deletions_bound_of_plans
#print axioms CubicTSP.SimultaneousDeletions.exists_markedGroupPlan
#print axioms CubicTSP.SimultaneousDeletions.simultaneous_deletions_bound

-- 17e. End-to-end `8/9` & strict-slack bridge and UNCONDITIONAL main theorems
#print axioms CubicTSP.EightNinths.theta3_exact_uniform_tour_cover
#print axioms CubicTSP.EightNinths.exists_localTriggerSpec
#print axioms CubicTSP.EightNinths.treeTrigger_bounds_and_avg
#print axioms CubicTSP.EightNinths.global_to_leaf_linearization
#print axioms CubicTSP.EightNinths.local_group_credit_ge_two_a
#print axioms CubicTSP.EightNinths.leaf_root_satisfiesUnrootedBound
#print axioms CubicTSP.EightNinths.leaf_child_satisfiesRootedBound
#print axioms CubicTSP.EightNinths.satisfiesTreeBounds_of_deletion_hyp
#print axioms CubicTSP.EightNinths.cubic_uniform_tour_cover_of_deletion_hyp
#print axioms CubicTSP.EightNinths.multigraph_uniform_tour_cover_of_deletion_hyp
#print axioms CubicTSP.EightNinths.target_eight_ninths_of_deletion_hyp
#print axioms CubicTSP.EightNinths.target_strict_slack_metric_tsp_of_deletion_hyp
#print axioms CubicTSP.EightNinths.simultaneousDeletionHypothesis_holds
#print axioms CubicTSP.EightNinths.cubic_uniform_tour_cover_unconditional
#print axioms CubicTSP.EightNinths.cubic_uniform_tour_cover_eight_ninths
#print axioms CubicTSP.EightNinths.cubic_uniform_tour_cover_strict_slack
#print axioms CubicTSP.EightNinths.multigraph_uniform_tour_cover_unconditional
#print axioms CubicTSP.EightNinths.target_cubic_eight_ninths_unconditional
#print axioms CubicTSP.EightNinths.target_eight_ninths_metric_tsp
#print axioms CubicTSP.EightNinths.target_strict_slack_metric_tsp
#print axioms CubicTSP.EightNinths.exists_deterministic_tour_strict_slack_metric_tsp

-- 18. Selected `CubicTSP.Challenge` Interface Theorems
#print axioms CubicTSP.Challenge.cubic_C0
#print axioms CubicTSP.Challenge.cubic_eleven_eighths
#print axioms CubicTSP.Challenge.quartic_eleven_eighths
#print axioms CubicTSP.Challenge.four_terminal_coset
#print axioms CubicTSP.Challenge.potts_all_integer_moments
#print axioms CubicTSP.Challenge.exact_rational_ledger_8_9
#print axioms CubicTSP.Challenge.las_vegas_mwu_simultaneous
#print axioms CubicTSP.Challenge.subcubic_all_T_domination
#print axioms CubicTSP.Challenge.path_transfer_11_8
#print axioms CubicTSP.Challenge.prism_uniform_sharpness
#print axioms CubicTSP.Challenge.squared_cycle_uniform_sharpness
#print axioms CubicTSP.Challenge.C10_sq_quarter_marginal_obstruction
#print axioms CubicTSP.Challenge.exact_eight_ninths_padding_mult_le_two
#print axioms CubicTSP.Challenge.matching_complement_four_thirds_even_and_odd
#print axioms CubicTSP.Challenge.block_gluing_uniform_tour_cover_eight_ninths
#print axioms CubicTSP.Challenge.block_gluing_uniform_tour_cover_strict_slack
#print axioms CubicTSP.Challenge.quartic_atom_C_bound
#print axioms CubicTSP.Challenge.quartic_quotient_C_bound
#print axioms CubicTSP.Challenge.quartic_atom_uniform_partition_bound
#print axioms CubicTSP.Challenge.quartic_atom_tour_cover_weight_bound
#print axioms CubicTSP.Challenge.lovasz_splitting_off
#print axioms CubicTSP.Challenge.K23_vs_triangle_pointwise
#print axioms CubicTSP.Challenge.edge_deletion_C_bound
#print axioms CubicTSP.Challenge.target_cubic_eight_ninths
#print axioms CubicTSP.Challenge.cubic_uniform_tour_cover_eight_ninths
#print axioms CubicTSP.Challenge.cubic_uniform_tour_cover_strict_slack
#print axioms CubicTSP.Challenge.target_eight_ninths_metric_tsp
#print axioms CubicTSP.Challenge.target_strict_slack_metric_tsp
#print axioms CubicTSP.Challenge.simultaneous_deletions_bound
#print axioms CubicTSP.Challenge.cubic_eleven_eighths_of_target_C0
#print axioms CubicTSP.Challenge.C0_nonvacuous_witnesses
#print axioms CubicTSP.Challenge.four_terminal_coset_equal_card
#print axioms CubicTSP.Challenge.blackboard_cap_identity

-- Explicit inhabitation / typecheck witness for Target_CubicUniformTourCoverEightNinths
example : CubicTSP.Challenge.Target_CubicUniformTourCoverEightNinths :=
  CubicTSP.Challenge.target_cubic_eight_ninths
