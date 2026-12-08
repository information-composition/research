import Release007

#print axioms Release007.Theorem1Statement
#print axioms Release007.Theorem2Statement
#print axioms Release007.stochastic_of_mass_eq
#print axioms Release007.theorem1_diagonal
#print axioms Release007.theorem2_diagonal_support
#print axioms Release007.quantum_mass_dichotomy
#print axioms Release007.tp_of_faithful_row_mass
#print axioms Release007.common_face_faithful
#print axioms Release007.one_hypothesis
#print axioms Release007.theorem2_diagonal
#print axioms Release007.kraus_support_invariant
#print axioms Release007.kraus_face_invariant
#print axioms Release007.Induction.theorem2_of_theorem1
#print axioms Release007.Graded.selectedGrade_one
#print axioms Release007.Graded.both_of_selected
#print axioms Release007.Harmonic.rayEq_powers
#print axioms Release007.Harmonic.ordered_word_intertwining
#print axioms Release007.Harmonic.transformer_equality_vectors
#print axioms Release007.Harmonic.hoppingMatrix_lower
#print axioms Release007.Harmonic.harmonic_integrable
#print axioms Release007.Harmonic.harmonic_pos
#print axioms Release007.Harmonic.harmonic_transformer
#print axioms Release007.Harmonic.harmonic_equality_ordered_words
#print axioms Release007.Harmonic.harmonic_homogeneous
#print axioms Release007.Harmonic.wordStage_invariant
#print axioms Release007.Harmonic.generator_intertwines_on_wordStage
#print axioms Release007.Analytic.tensor_derivative_uniform
#print axioms Release007.Harmonic.mean_equal_tuple
#print axioms Release007.Harmonic.normalizedMean_pd
#print axioms Release007.Harmonic.normalized_homogeneous
#print axioms Release007.Harmonic.normalized_transformer
#print axioms Release007.Harmonic.normalized_equality_words
#print axioms Release007.Harmonic.generalized_apex
#print axioms Release007.Harmonic.apex_saturation
#print axioms Release007.Harmonic.physical_contact_words
#print axioms Release007.Harmonic.suffix_attained_descent
#print axioms Release007.Analytic.Schur.intertwiner_unitary
#print axioms Release007.Graded.selectedGrade_two_of_hinge_interpolation
#print axioms Release007.Graded.quantum_spectator_erosion
#print axioms Release007.Harmonic.canonical_prefix_exists
#print axioms Release007.Harmonic.unary_mean
#print axioms Release007.Harmonic.maximal_physical_branch
#print axioms Release007.Harmonic.no_target_above_sources
#print axioms Release007.Harmonic.PrefixTree.trace_complete
#print axioms Release007.Harmonic.irreducible_tree_exists
#print axioms Release007.Harmonic.raw_pairing
#print axioms Release007.Harmonic.metric_charged_state
#print axioms Release007.Harmonic.metric_trace_complete
#print axioms Release007.Harmonic.metric_branch_state
#print axioms Release007.Harmonic.isometric_branches_tni
#print axioms Release007.Harmonic.physical_log_grade
#print axioms Release007.Harmonic.matched_residual
#print axioms Release007.Harmonic.PrefixPool.slice_complete
#print axioms Release007.Harmonic.PrefixPool.anchor_complete
#print axioms Release007.Harmonic.PrefixPool.actual_factor_transport
#print axioms Release007.Harmonic.computed_metric_denominator
#print axioms Release007.Graded.selected_torsionfree
#print axioms Release007.Harmonic.PrefixPool.two_sided_transport
#print axioms Release007.Harmonic.physical_multiplicity_branch
#print axioms Release007.Harmonic.anchorBudget_one
#print axioms Release007.Harmonic.normalizedFlags
#print axioms Release007.Harmonic.PrefixChoice.anchor_grade_height
#print axioms Release007.Harmonic.physical_refinement
#print axioms Release007.Harmonic.actual_log_conservation
#print axioms Release007.Harmonic.cut_inherits_physical_ratio
#print axioms Release007.Harmonic.actual_charge_sector
#print axioms Release007.Harmonic.attained_comparator
#print axioms Release007.Harmonic.residue_comparator
#print axioms Release007.Harmonic.acquire_all_heights
#print axioms Release007.Harmonic.PrefixChoice.acquire_sector
#print axioms Release007.Harmonic.PrefixTree.unique_index
#print axioms Release007.Harmonic.physical_positive_top
#print axioms Release007.Harmonic.PrefixChoice.labelsEquiv
#print axioms Release007.Harmonic.PrefixChoice.tied_height
#print axioms Release007.Harmonic.PrefixChoice.augmented_sector
#print axioms Release007.Harmonic.PrefixChoice.retained_sector
#print axioms Release007.Harmonic.PrefixChoice.diagnostic_projects
#print axioms Release007.Harmonic.PrefixChoice.log_positive_top
#print axioms Release007.Harmonic.PrefixChoice.full_active_diagnostic_iff
#print axioms Release007.Harmonic.PrefixChoice.lower_state_replacement
#print axioms Release007.Harmonic.exterior_erosion_iff
#print axioms Release007.Harmonic.actual_height_peel
#print axioms Release007.Harmonic.ExteriorLayout.local_after_induction
#print axioms Release007.Harmonic.exists_common_primary_pad
#print axioms Release007.Harmonic.ExteriorLayout.direction_from_valid_grades
#print axioms Release007.Graded.exists_first_padding
#print axioms Release007.Harmonic.exterior_charts
#print axioms Release007.Harmonic.all_exterior_directions
#print axioms Release007.StrictRaw.raw_of_normalized
#print axioms Release007.Graded.Peel.restore_strict_raw
#print axioms Release007.StrictRaw.Experiment.power_to_catalyst
#print axioms Release007.StrictRaw.normalized_of_large_sample
#print axioms Release007.Graded.both_of_strict
#print axioms Release007.Graded.RawFlagTable.actual_common_on_flags
#print axioms Release007.Graded.RawFlagTable.residual_entropies
#print axioms Release007.Graded.both_of_classical_tests
#print axioms Release007.Graded.RareAtlas.scaled_gap
#print axioms Release007.Graded.RawFlagTable.real_tropical
#print axioms Release007.Graded.RawFlagTable.actual_ratio
#print axioms Release007.StrictRaw.certificate_of_effective
#print axioms Release007.Graded.RareAtlas.assembled_tropical
#print axioms Release007.Graded.RareAtlas.assembled_effective
#print axioms Release007.Graded.both_of_scalar_interpolation

-- Project-specific closure with the prior classical theorem explicit.
#check Release007.Graded.both_of_ffht
#print axioms Release007.Graded.both_of_ffht
#print axioms Release007.Graded.physical_bounded_window
#print axioms Release007.RegisterModel.faithful_joint
#print axioms Release007.RegisterModel.singular_joint

-- Unconditional release endpoints, including the previously external classical step.
#check Release007.positive_quantum_catalysis
example : Release007.Theorem1Statement := Release007.faithful_quantum_catalysis
example : Release007.Theorem2Statement := Release007.singular_quantum_catalysis
#print axioms Release007.positive_quantum_catalysis
#print axioms Release007.faithful_quantum_catalysis
#print axioms Release007.singular_quantum_catalysis
#print axioms Release007.StrictRaw.FFHT.finite_large_sample
#check Release007.Graded.selected_quantum_catalysis
#print axioms Release007.Graded.selected_quantum_catalysis
#check Release007.Operational.raw_faithful_iff
#check Release007.Operational.normalized_with_support_iff
#print axioms Release007.Operational.raw_faithful_iff
#print axioms Release007.Operational.normalized_with_support_iff
