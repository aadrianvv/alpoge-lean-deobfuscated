"""Build and audit rational abc, optionally comparing the original project 11 statements."""
import argparse
import csv
from functools import cache
from pathlib import Path
import re
import subprocess
import sys

import inventory

ROOT = Path(__file__).resolve().parents[1]

# Audit the conditional reductions and their independent inputs, including
# the separate family in the second projection of P.M29792.
AUDIT = """
open RationalAbcReading

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``abc_and_logGap_of_prime_selection, ``factorization_data, ``intermediateScaleBound,
      ``WeightedCount.weighted_dimension_bound, ``WeightedCount.certificate_scale_balance,
      ``WeightedCount.polynomial_with_support, ``Auxiliary.auxiliary_polynomial,
      ``Elimination.divisor_preserves_support, ``Elimination.polynomial_dependence,
      ``Elimination.reduce_subspace_preserving_image, ``Elimination.unique_box_remainder,
      ``Elimination.weighted_remainder_bound,
      ``Elimination.filtration_mono, ``Elimination.filtration_mul,
      ``Elimination.generators_le_filtration, ``Elimination.map_mem_filtration,
      ``Elimination.monic_relation_of_filtration,
      ``Elimination.eliminate_variable_from_pair, ``Elimination.reduce_ideal_powers,
      ``Elimination.descend_from_ideal_power, ``Elimination.ideal_power_descent,
      ``Elimination.extract_irreducible_factor,
      ``Elimination.one_slot_grid_vanishing,
      ``Elimination.dvd_exponent_of_pderiv_zero, ``Elimination.exists_frobenius_root_of_dvd_exponents,
      ``Elimination.irreducible_has_nonzero_partial,
      ``Elimination.homogeneous_lift_from_level_zero,
      ``Elimination.coeff_restrictToCoordinate, ``Elimination.prime_nsmul_singleCoordinateFamily,
      ``Elimination.eval_singleCoordinate_expand, ``Elimination.multiplicative_eval_nsmul,
      ``Elimination.coeff_prime_shift, ``Elimination.eval_above_depth,
      ``Elimination.derivative_preserves_closed_support, ``Elimination.additionCarry_mem,
      ``Elimination.weighted_simplex_lower_bound, ``Elimination.weighted_simplex_upper_bound,
      ``Elimination.finite_weight_sublevel,
      ``Elimination.slice_commutes_with_translation,
      ``Elimination.WittMultiplicativePolynomial.coeff_frobenius_shift,
      ``Elimination.WittMultiplicativePolynomial.coeff_top_frobenius_zero,
      ``Elimination.one_slot_zero_criterion_of_reduction, ``Elimination.one_slot_zero_criterion,
      ``Elimination.translate_derivative, ``Membership.indexWeight_mono,
      ``Certificates.weight_of_derivative_term, ``Elimination.derivative_vanishingAt,
      ``Elimination.derivative_pow_mem_slot_span,
      ``Elimination.derivative_map_ringHom,
      ``Elimination.first_derivative_variable,
      ``Elimination.first_derivative_partial_sum,
      ``Elimination.partial_zero_of_first_derivatives_zero,
      ``Elimination.frobeniusFamily_integer, ``Elimination.frobeniusFamily_sub,
      ``Elimination.frobeniusFamily_coeff, ``Elimination.frobeniusFamily_weight,
      ``Elimination.map_integer_aeval, ``Elimination.integer_witt_aeval,
      ``Elimination.grid_scaled_slot_sum, ``Elimination.grid_digit_weight_sum,
      ``Elimination.grid_substitution_eval, ``Elimination.grid_substitution_weight,
      ``Membership.intCast_degreeBound, ``Membership.weight_of_totalDegree,
      ``Elimination.variable_mem_coordinateComplement,
      ``Elimination.isolateCoordinate_X_self,
      ``Elimination.isolateCoordinate_X_other,
      ``Elimination.isolateCoordinate_complement,
      ``Elimination.restoreCoordinate_X,
      ``Elimination.restoreCoordinate_C,
      ``Elimination.restore_isolateCoordinate,
      ``Elimination.isolate_restoreCoordinate,
      ``Elimination.isolateCoordinate_pderiv,
      ``Elimination.monomial_erase_mem_coordinateComplement,
      ``Elimination.isolateCoordinate_monomial,
      ``Elimination.indexWeight_single_weighted,
      ``Elimination.monomial_mem_exactWeight_of_eq,
      ``Elimination.prod_mem_exactWeight,
      ``Elimination.det_mem_exactWeight,
      ``Elimination.isolateCoordinate_coeff_exactWeight,
      ``Elimination.le_saturation,
      ``Elimination.mem_saturation_of_smul,
      ``Elimination.exists_dependent_iterate,
      ``Elimination.iterate_mem_saturation,
      ``Elimination.card_le_of_mem_saturation,
      ``Elimination.PolynomialDerivationPreservesDegree.smul,
      ``Elimination.PolynomialDerivationPreservesDegree.natDegree_X_pow_le,
      ``Elimination.PolynomialDerivationPreservesDegree.natDegree_le,
      ``Elimination.PolynomialDerivationPreservesDegree.iterate_natDegree_le,
      ``Elimination.sum_smul_eq_coeff_matrix,
      ``Elimination.det_mem_iterate_span,
      ``Elimination.linearIndependent_derivative_iterates,
      ``Elimination.PolynomialDerivationPreservesDegree.linearIndependent_iterates,
      ``Elimination.PolynomialDerivationPreservesDegree.det_ne_zero,
      ``Elimination.translation_on_complement,
      ``Elimination.witt_derivative_commute,
      ``Elimination.monomial_derivative_integer_coefficient,
      ``Elimination.integer_derivative_coefficient_degree,
      ``Elimination.integer_derivative_coefficient_symmetry,
      ``Elimination.derivative_coeff_integer_sum,
      ``Elimination.eval_polynomial_sum,
      ``Elimination.derivative_eigen_of_witt_multiplicativity,
      ``Elimination.witt_multiplicativity_of_derivative_eigen,
      ``Elimination.integer_derivative_sum_mem,
      ``Elimination.eval_monomial_map_family,
      ``Elimination.eval_zero_family_constantCoeff,
      ``Elimination.polynomial_eq_of_witt_evaluations,
      ``Elimination.coeff_dualCoefficientPolynomial,
      ``Elimination.support_dualCoefficientPolynomial,
      ``Elimination.eval_dualCoefficientPolynomial,
      ``Elimination.mapFamily_algebraMap_self,
      ``Elimination.exists_coefficient_polynomial,
      ``Elimination.translate_dualCoefficientPolynomial,
      ``Elimination.derivative_dualCoefficientPolynomial,
      ``Elimination.operator_representation_convolution,
      ``Elimination.finite_normalized_weight_sublevel,
      ``Elimination.derivative_weightBelow_one,
      ``Elimination.derivative_preserves_truncatedSpace,
      ``Elimination.derivative_zero_above_truncatedSpace,
      ``Elimination.strictDerivative_apply,
      ``Elimination.strictDerivative_pow_apply,
      ``Elimination.strictOperatorValue_apply,
      ``Elimination.strict_operator_representation,
      ``Elimination.exists_truncatedSpace,
      ``Elimination.WittMultiplicativePolynomial.derivative_eigen,
      ``Elimination.WittMultiplicativePolynomial.mul_mem_coefficientDegreeSpan,
      ``Elimination.WittOperatorRepresentation.coefficients_commute,
      ``Elimination.WittOperatorRepresentation.mul_mem_operatorDegreeSpan,
      ``Elimination.WittOperatorRepresentation.exists_multiplicative_polynomial,
      ``Elimination.exists_strict_operator_representation,
      ``Elimination.witt_derivative_prime_shift,
      ``Elimination.exists_preceding_derivative_power,
      ``Elimination.eliminate_top_coordinate_by_determinant,
      ``Elimination.first_derivative_mul_commuted,
      ``Elimination.first_derivative_variable_mem_complement,
      ``Elimination.first_derivative_mem_complement,
      ``Elimination.first_derivative_top_eq_partial,
      ``Elimination.conjugateCoordinateOperator_apply,
      ``Elimination.conjugateCoordinateOperator_iterate,
      ``Elimination.conjugate_first_derivative,
      ``Elimination.derivative_pow_exactWeight_general,
      ``Elimination.top_coordWeight_eq_one,
      ``Elimination.indexWeight_eq_nsmul_slotDegree,
      ``Elimination.derivative_pow_mem_ideal_of_slot_span,
      ``Elimination.multislot_zero_criterion_of_one_slot, ``Elimination.multislot_zero_criterion,
      ``Elimination.supported_omit_iff_exponent_zero,
      ``Elimination.pderiv_preserves_omitted_coordinate,
      ``Elimination.pderiv_omitted_coordinate_zero,
      ``Elimination.first_derivative_preserves_omitted_top_coordinate,
      ``Elimination.first_derivative_omitted_top_coordinate_zero,
      ``Elimination.exists_last_nonzero_iterate,
      ``Elimination.first_derivative_level_power,
      ``Elimination.eliminate_slot_partials,
      ``Elimination.nonzero_level_zero_derivative,
      ``Elimination.weight_of_aeval_difference, ``Elimination.translated_variable_weight,
      ``Membership.digitWeight_eq,
      ``Elimination.grid_extension_of_vanishing_transport,
      ``Elimination.grid_substitution_vanishing, ``Elimination.grid_extension,
      ``Elimination.grid_extension_from_level_zero,
      ``Elimination.product_weight_extremes, ``Elimination.ideal_power_derivative_bound,
      ``LocalEstimate.explicit_height_bounds, ``LocalEstimate.scale_inequalities,
      ``LocalEstimate.choose_local_parameters, ``LocalEstimate.gaussianPairs_eq_withDensity,
      ``LocalEstimate.second_coordinate_tail, ``LocalEstimate.slab_measure_bound,
      ``LocalEstimate.gaussian_upper_tail, ``LocalEstimate.residual_product_law,
      ``LocalEstimate.joint_gaussian_tail, ``LocalEstimate.map_flattenPairs,
      ``LocalEstimate.pairPredictor_apply, ``LocalEstimate.pairPredictor_variance,
      ``LocalEstimate.pair_threshold_tail, ``LocalEstimate.normalization_parameters,
      ``LocalEstimate.scale_from_normalization, ``LocalEstimate.normalize_relative_upper,
      ``LocalEstimate.normalize_relative_lower,
      ``LocalEstimate.box_measure_bounds, ``LocalEstimate.uniform_shift_cost,
      ``LocalEstimate.BoxParameters.volume_secondCylinder, ``LocalEstimate.BoxParameters.volume_reflectedCylinder,
      ``LocalEstimate.exists_flat_boxes, ``LocalEstimate.BoxParameters.retained_eq_cylinder,
      ``LocalEstimate.BoxParameters.IsGood.mass_pos, ``LocalEstimate.BoxParameters.IsGood.cube_le_twice_mass,
      ``LocalEstimate.BoxParameters.IsGood.cut_error, ``LocalEstimate.BoxParameters.exists_cut_growth_constant,
      ``LocalEstimate.exists_uniform_boxes, ``LocalEstimate.BoxParameters.IsGood.cutMass_le_count,
      ``LocalEstimate.BoxParameters.exists_count_upper_bound,
      ``LocalEstimate.BoxParameters.exists_count_probability_bound,
      ``LocalEstimate.exists_simplex_growth_constant, ``LocalEstimate.scaled_volume_le_latticePoints,
      ``LocalEstimate.latticePoints_le_scaled_volume, ``LocalEstimate.exists_box_with_small_growth,
      ``LocalEstimate.support_translate, ``LocalEstimate.translatedWeightAbove_eq,
      ``LocalEstimate.local_division, ``LocalEstimate.congruent_point_mono,
      ``LocalEstimate.transfer_congruent_points,
      ``LocalEstimate.finite_truncatedSpace, ``LocalEstimate.finrank_le_gain,
      ``LocalEstimate.point_in_translated_span, ``LocalEstimate.cancel_mem_dualWeightAtLeast,
      ``LocalEstimate.point_pairing_eq_zero, ``LocalEstimate.weight_pairing_eq_zero,
      ``LocalEstimate.cutoffConstraints_le, ``LocalEstimate.lift_length_bounds,
      ``LocalEstimate.action_sub_mem, ``LocalEstimate.pair_action,
      ``LocalEstimate.coefficientPolynomial_support, ``LocalEstimate.pair_grid_eq_zero,
      ``LocalEstimate.pair_constraints_eq_zero, ``LocalEstimate.projection_cutoffs,
      ``LocalEstimate.low_weight_projection_vanishes,
      ``LocalEstimate.GridAction.supported_monomial,
      ``LocalEstimate.GridAction.nilpotent_of_constant_zero,
      ``LocalEstimate.monomial_shift_and_units,
      ``Certificates.certificate_from_balance, ``Certificates.certificates_of_elimination,
      ``abc_and_logGap_of_elimination, ``WeightedPoint.polynomial_bounds,
      ``WeightedPoint.point_and_weights, ``WeightedPoint.prime_avoiding_bc,
      ``WeightedPoint.radical_bound, ``abc_and_logGap_of_second_stage,
      ``UniformTransfer.extended_size_bounds, ``UniformTransfer.uniform_transfer,
      ``Preliminary.size_construction,
      ``Preliminary.raw_rule_estimate_of_supply,
      ``Preliminary.Selection.raw_selection,
      ``Preliminary.Selection.selection_from_sizes,
      ``Preliminary.Selection.raw_rule_estimate_of_levels,
      ``Preliminary.Selection.rank_selection,
      ``Preliminary.Selection.raw_rule_estimate_of_integer_supply,
      ``Preliminary.ResidueSampling.variation_pi_le,
      ``Preliminary.ResidueSampling.match_by_permutation,
      ``Preliminary.ResidueSampling.variation_remainders_le_sum,
      ``Preliminary.ResidueSampling.sampling_of_experiment,
      ``Preliminary.ResidueSampling.sampling_of_laws,
      ``Preliminary.ResidueSampling.size_construction_of_sampling_laws,
      ``Preliminary.ResidueSampling.Coordinates.laws,
      ``Preliminary.ResidueSampling.Coordinates.sampling,
      ``Preliminary.ResidueSampling.Coordinates.size_construction_of_coordinates,
      ``Preliminary.ResidueSampling.Coordinates.post_of_coordinates,
      ``Preliminary.ResidueSampling.Coordinates.sample_via_tuple,
      ``Preliminary.Selection.IntegerFrame.AtomicSteps.compares,
      ``Preliminary.Selection.IntegerGrid.choose_prime,
      ``Preliminary.Selection.localComposition_of_coordinates,
      ``Preliminary.Selection.IntegerFrame.samples_of_box,
      ``Preliminary.Selection.weight_sum,
      ``Preliminary.Selection.weight_variance,
      ``Preliminary.Selection.comparison_error,
      ``Preliminary.Selection.cut_error,
      ``Preliminary.Selection.integer_supply_of_grid,
      ``Preliminary.Selection.rank_selection_of_grid,
      ``Preliminary.Selection.raw_rule_estimate_of_grid,
      ``Preliminary.RecursiveGrid.zero_of_grid,
      ``Preliminary.recursive_grid_extension,
      ``Preliminary.RecursiveGrid.elimination_witness, ``Preliminary.recursive_grid_extension_holds,
      ``LocalGeometry.PrimeGeometry.Estimates.combineLocalBounds,
      ``LocalGeometry.PrimeGeometry.Estimates.local_estimate,
      ``LocalGeometry.PrimeGeometry.Estimates.sampled_length_estimate,
      ``abc_and_logGap_of_local_estimates, ``abc_and_logGap_of_sampled_rules,
      ``Preliminary.Selection.IntegerFrame.IntegerPotential.encodes,
      ``Preliminary.Selection.IntegerFrame.potential_budget,
      ``Preliminary.Selection.IntegerFrame.normalize_balance,
      ``Preliminary.Selection.IntegerFrame.Approximates.same_local,
      ``Preliminary.Selection.IntegerFrame.Approximates.same_cut,
      ``Preliminary.Selection.potential_shift_bound,
      ``Preliminary.Levels.round_level,
      ``Preliminary.Levels.binary_height,
      ``Preliminary.Levels.add_levels,
      ``Preliminary.Levels.assemble,
      ``Preliminary.Levels.canonical_assemble,
      ``Preliminary.Levels.level_lift_estimate,
      ``Preliminary.Levels.size_construction_of_single_supply,
      ``Preliminary.Levels.LocalModel.witness_rules,
      ``Preliminary.Levels.CommonSupply.single,
      ``Preliminary.Levels.CommonSupply.realized,
      ``Preliminary.Levels.size_construction_of_systems,
      ``Preliminary.ResidueSampling.Coordinates.centered_law,
      ``Preliminary.ResidueSampling.Coordinates.finiteBoxTest_iff,
      ``Preliminary.terminal_reduction,
      ``Preliminary.product_cutoff, ``Preliminary.product_weights,
      ``Preliminary.product_reduction, ``Preliminary.product_extension,
      ``Preliminary.terminal_of_transfers, ``Preliminary.factor_transfer,
      ``Preliminary.copy_transfer, ``Preliminary.relation_transfer,
      ``Preliminary.terminal_vanishing, ``Preliminary.local_reduction,
      ``Preliminary.preliminary_transfer_of_grid, ``Preliminary.uniform_prime_selection_of_grids,
      ``Preliminary.uniform_local_selection, ``Preliminary.uniform_prime_selection_of_rules,
      ``Preliminary.explicit_raw_rule_estimate,
      ``Preliminary.discretize, ``Preliminary.evaluation_bound, ``Preliminary.expanded_representative,
      ``Preliminary.expanded_admissibility, ``Preliminary.stage_systems_well_formed,
      ``Preliminary.stage_separated, ``Preliminary.fixed_reduction,
      ``Preliminary.localBounds_of_exponent, ``Preliminary.minimum_grid_extension,
      ``Preliminary.uniform_preliminary_selection, ``Preliminary.uniform_prime_selection_of_local,
      ``UniformTransfer.uniform_prime_selection, ``UniformTransfer.pointwise_transfer,
      ``UniformTransfer.extended_input_bounds, ``UniformTransfer.extended_point_admissible,
      ``UniformTransfer.extended_relations_vanish, ``UniformTransfer.vanishing_transfer,
      ``UniformTransfer.substitution_descent, ``UniformTransfer.stage_lift,
      ``UniformTransfer.substitution_omits_homogenizing_head,
      ``UniformTransfer.stage_lift_holds, ``UniformTransfer.pointwise_transfer_holds,
      ``Lifts.HadamardSpace.exists_geodesic, ``Lifts.HadamardSpace.cn_inequality,
      ``Lifts.MetricCone.coneInner_le_mul_coneNorm, ``Lifts.MetricCone.coneInner_smul_left,
      ``Lifts.four_mul_dist_half_sq, ``Lifts.dist_half_smul_le, ``Lifts.half_scale_distance,
      ``Lifts.stepDecay_bounds,
      ``Lifts.inverse_fifth_le_one_div_sixteen,
      ``Lifts.stepDecay_error_bounds,
      ``Lifts.stepDecay_residual_bound,
      ``Lifts.two_mul_le_tenth_pow,
      ``Lifts.scale_width_bounds,
      ``Lifts.prime_scale_bounds,
      ``Lifts.scale_count_le_lam,
      ``Lifts.scale_count_ratio_bounds,
      ``Lifts.scale_inverse_weight_le,
      ``Lifts.scale_ceiling_error_le,
      ``Lifts.scale_sqrt_ratio_bounds,
      ``Lifts.scale_ratio_bounds,
      ``Lifts.scale_ratio_bounds_of_pow,
      ``Lifts.transport_witness,
      ``Lifts.orbit_value_unique,
      ``Lifts.exists_orbit_map,
      ``Lifts.orbit_map_equivariant,
      ``Lifts.exists_equivariant_orbit_map,
      ``Lifts.stabilizer_fixed_of_generic,
      ``Lifts.equivariant_extension_on,
      ``Lifts.equivariant_extension,
      ``Lifts.equivariant_choice,
      ``Lifts.choose_model,
      ``Lifts.choose_fourth_term,
      ``Lifts.SupportedOn.pair,
      ``Lifts.extend_independence,
      ``Lifts.MetricCone.coneInner_concave, ``Lifts.MetricCone.coneNorm_geodesic_sq,
      ``Lifts.MetricCone.coneInner_add_le_box, ``Lifts.MetricCone.coneNorm_box_sq,
      ``Lifts.MetricCone.box_comm, ``Lifts.MetricCone.dist_self_box,
      ``Lifts.MetricCone.smul_box, ``Lifts.MetricCone.box_smul_add,
      ``Lifts.MetricCone.dist_box_le, ``Lifts.MetricCone.geodesic_eq_box,
      ``Lifts.MetricCone.sum_weighted_dist_sq, ``Lifts.MetricCone.FlatCone.box_assoc,
      ``Lifts.HadamardSpace.dist_geodesic_le, ``Lifts.HadamardSpace.lipschitz_map_geodesic,
      ``Lifts.HadamardSpace.isometry_map_geodesic, ``Lifts.closedConvex_preimage_ball,
      ``Lifts.sum_slotWeight,
      ``Lifts.control_sum_defect,
      ``Lifts.dist_sq_le_of_coneInner_ge,
      ``Lifts.compare_scales,
      ``Lifts.projectLogWidth_sub_le,
      ``Lifts.projectLogWidth_le,
      ``Lifts.projectLogWidth_bounds,
      ``Lifts.logWidth_sub_le,
      ``Lifts.le_logWidth,
      ``Lifts.lt_logWidth,
      ``Lifts.liftScaleBounds_of_sizeConstruction,
      ``Lifts.HadamardSpace.ClosedConvex.hadamardSpace,
      ``Lifts.HadamardSpace.quadrilateral_inequality,
      ``Lifts.HadamardSpace.reshetnyak_inequality,
      ``Lifts.HadamardSpace.exists_closestPoint,
      ``Lifts.HadamardSpace.pythagorean_of_minimal,
      ``Lifts.HadamardSpace.existsUnique_closestPoint,
      ``Lifts.HadamardSpace.proj_spec,
      ``Lifts.HadamardSpace.dist_proj_proj_le,
      ``Lifts.HadamardSpace.lipschitzWith_proj,
      ``Lifts.HadamardSpace.dist_proj_sq_le,
      ``Lifts.HadamardSpace.IsGeodesicRay.tendsto_busemann,
      ``Lifts.HadamardSpace.IsGeodesicRay.lipschitzWith_busemann,
      ``Lifts.HadamardSpace.IsGeodesicRay.tendsto_sq_dist_quotient,
      ``Lifts.HadamardSpace.IsGeodesicRay.squaredDistanceLimit_eq,
      ``Lifts.MetricCone.isGeodesicRay_smul,
      ``Lifts.MetricCone.coneNorm_mul_busemann_smul,
      ``Lifts.MetricCone.busemann_smul,
      ``Lifts.MetricCone.IsConeOrthogonal.busemann_add_eq_zero,
      ``Lifts.coneInner_left_box,
      ``Lifts.dist_box_two_smul_sq,
      ``Lifts.two_point_identities,
      ``Lifts.two_point_component_identities,
      ``Lifts.test_family_norm_deficit,
      ``Lifts.choose_test_family,
      ``Lifts.MetricCone.labelledFamily_apply,
      ``Lifts.MetricCone.comb_eq_box_of_tail_zero,
      ``Lifts.MetricCone.sum_dist_truncateTail,
      ``Lifts.MetricCone.tail_distance,
      ``Lifts.joinDigits_low_high,
      ``Lifts.lowDigit_projMod,
      ``Lifts.highDigits_projMod,
      ``Lifts.DigitSplitModel.uniform_digits,
      ``Lifts.DigitSplitModel.uniform_digit_pairs,
      ``Lifts.DigitSplitModel.scaled_ref_digits,
      ``Lifts.liftLevel_preShift,
      ``Lifts.preShift_ref,
      ``Lifts.diagonal_identity,
      ``Lifts.preIterate_diagonal,
      ``Lifts.DigitSplitModel.ref_split,
      ``Lifts.MetricCone.labelled_tail_distance,
      ``Lifts.extendByZero_apply,
      ``Lifts.sum_supportImage,
      ``Lifts.card_supportImage,
      ``Lifts.intCast_ne_of_sub_lt_charP,
      ``Lifts.disjoint_shift_slot_indices,
      ``Lifts.test_family_exists,
      ``Lifts.ReferenceFamily.Parameters.count_le_prime,
      ``Lifts.ReferenceFamily.Tower.referenceFamily_good,
      ``Lifts.ReferenceFamily.LiftMap.goodReference_push,
      ``Lifts.ReferenceFamily.LiftSystem.referenceFamily_good,
      ``Lifts.binEntropy_le_sqrt,
      ``Lifts.prime_ge_seven_of_scale,
      ``Lifts.entropy_scale_bound,
      ``Lifts.step_width_bounds,
      ``Lifts.prime_parameter_bounds,
      ``Lifts.NumericalErrorFull.inverse_scale_error_bound,
      ``Lifts.NumericalErrorFull.intervalPenalty_le_logarithmicWidth,
      ``Lifts.NumericalErrorFull.numerical_error_bound,
      ``Lifts.NumericalErrorFull.weighted_sum_step_margin,
      ``Lifts.NumericalErrorFull.weighted_sum_normalization,
      ``Lifts.sampleCoord_injective,
      ``Lifts.sampleCoord_bounds,
      ``Lifts.dist_replace_slot_le,
      ``Lifts.sample_energy_le,
      ``Lifts.choose_samples,
      ``Lifts.coordinateShear_inverse,
      ``Lifts.coordinateShear_bijective,
      ``Lifts.coordinateShearDrop_surjective,
      ``Lifts.CoordinateSample.indep_coordinate_pair,
      ``Lifts.CoordinateSample.indep_adjacentPair_otherCoordinates,
      ``Lifts.ShiftedBoxEstimate.dist_coneSum_le,
      ``Lifts.ShiftedBoxEstimate.shiftedProjectionHom_surjective,
      ``Lifts.ShiftedBoxEstimate.scale_strictAnti,
      ``Lifts.ShiftedBoxEstimate.sample_shift_le,
      ``Lifts.shifted_box_estimate,
      ``Lifts.LineAverage.extend_apply,
      ``Lifts.line_average_distance,
      ``Lifts.BoxInit.Calculus.box_equivariant,
      ``Lifts.BoxInit.Calculus.box_dominated,
      ``Lifts.BoxInit.initialize_box,
      ``Lifts.PreScaling.Radix.digit_join,
      ``Lifts.PreScaling.Radix.reconstruct_add,
      ``Lifts.PreScaling.Radix.sum_fiber_iff,
      ``Lifts.PreScaling.Model.iterate_level_zero,
      ``Lifts.PreScaling.Model.iterate_succ,
      ``Lifts.PreScaling.Model.iterate_regular_le,
      ``Lifts.PreScaling.Model.iterate_pre,
      ``Lifts.NormalizedAverageDistance.dist_box_shift_sq_le,
      ``Lifts.NormalizedAverageDistance.coneInner_sub_le_norm_mul_dist,
      ``Lifts.NormalizedAverageDistance.pairing_lower_bound,
      ``Lifts.NormalizedAverageDistance.normalized_quadratic_distance_le,
      ``Lifts.NormalizedAverageDistance.normalized_distance_split,
      ``Lifts.normalized_average_distance,
      ``Lifts.NormalizedAverage.sum_slotWeight,
      ``Lifts.NormalizedAverage.sum_weighted_error_le,
      ``Lifts.NormalizedAverage.coneNorm_mul_sum_defect_le,
      ``Lifts.NormalizedAverage.normalized_average_distance_le,
      ``Lifts.RationalApproxStep.residue_reconstruction,
      ``Lifts.RationalApproxStep.ApproximationData.rational_approximation,
      ``Lifts.RationalApproxStep.ApproximationData.rational_approximation_step,
      ``Lifts.RationalApproxStep.triangular_induction,
      ``Lifts.RationalApproxStep.ApproximationData.rational_diagonal_assembly,
      ``Lifts.ResidueCongruence.residue_sub_of_no_wrap,
      ``Lifts.ResidueCongruence.ResidueModel.divisible_shift_bound,
      ``Lifts.ResidueCongruence.ResidueModel.shifted_box_bound,
      ``Lifts.ResidueCongruence.ResidueModel.congruence_transfer,
      ``Lifts.ResidueCongruence.ResidueModel.residue_congruence_step,
      ``Lifts.ModelComparison.DrawLaws.comparison_of_uniform_pair,
      ``Lifts.ModelComparison.DrawLaws.small_disagreement,
      ``Lifts.ModelComparison.input_correction_bounds,
      ``Lifts.ModelComparison.modular_carry_bounds,
      ``Lifts.ModelComparison.product_entropy_bound,
      ``Lifts.ModelComparison.evaluate_independent_input,
      ``Lifts.ModelComparison.compare_model_to_reference,
      ``Lifts.ModelComparison.compare_approximation_to_model,
      ``Membership.factors, ``Membership.first_stage, ``Membership.second_stage,
      ``Membership.radical_bound_from_certificate, ``abc_and_logGap_of_elimination_and_selection,
      ``abc_and_logGap_of_grids_and_rules,
      ``abc_and_logGap_of_selection, ``abc_and_logGap_of_recursive_grid_and_rules,
      ``abc_and_logGap_of_first_stage,
      ``Preliminary.Exchange.single_exchange_le, ``Preliminary.Exchange.single_exchange,
      ``Preliminary.Exchange.single_exchange_of_hadamard,
      ``Preliminary.ResidueSampling.Experiment.Laws.uniform_event,
      ``Preliminary.ResidueSampling.Experiment.Laws.uniform_addHom,
      ``Preliminary.ResidueSampling.Experiment.Laws.uniform_pair,
      ``Preliminary.Exchange.pairMarginalUniform_of_coordinates,
      ``Preliminary.Exchange.single_exchange_of_sampling_laws,
      ``Preliminary.Exchange.single_exchange_of_coordinates,
      ``Preliminary.Exchange.uniform_shear_of_localComposition,
      ``Preliminary.Exchange.affineNode_injective, ``Preliminary.Exchange.extendAffine_node,
      ``Preliminary.Exchange.sum_affineNodes,
      ``Preliminary.Exchange.ProjectiveInterpolation.interpolate_congr,
      ``Preliminary.Exchange.ProjectiveInterpolation.inner_le,
      ``Preliminary.Exchange.ProjectiveInterpolation.norm_le,
      ``Preliminary.Exchange.ProjectiveInterpolation.disjoint_test,
      ``Preliminary.Exchange.ProjectiveInterpolation.indexedAffine_eq,
      ``Preliminary.Exchange.ProjectiveInterpolation.affine_of_projective,
      ``Preliminary.Exchange.ProjectiveInterpolation.restrictToResidues,
      ``Preliminary.Exchange.ProjectiveInterpolation.interpolation_test,
      ``Preliminary.Exchange.ProjectiveInterpolation.fibre_identity,
      ``Preliminary.Exchange.ProjectiveInterpolation.single_exchange,
      ``Preliminary.Exchange.firstRow,
      ``Preliminary.Exchange.secondRow,
      ``Preliminary.Exchange.uniform_projective_rows,
      ``Preliminary.Exchange.LevelSystem.unitValue_succ,
      ``Preliminary.Exchange.LevelSystem.split_pair,
      ``Preliminary.Exchange.LevelSystem.pair_norm_sq,
      ``Preliminary.Exchange.segment_one,
      ``Preliminary.Exchange.ProjectiveInterpolation.pair_identity_of_segments,
      ``Preliminary.Exchange.ProjectiveInterpolation.single_exchange_of_segments,
      ``Preliminary.Exchange.ProjectiveInterpolation.dense_sequence,
      ``Preliminary.Exchange.ProjectiveInterpolation.probe_tendsto,
      ``Preliminary.Exchange.ProjectiveInterpolation.off_nodes_of_density,
      ``Preliminary.Exchange.window_subset,
      ``Preliminary.Exchange.window_moments,
      ``Preliminary.Exchange.affine_energy,
      ``Preliminary.Exchange.valid_windowProfile,
      ``Preliminary.Exchange.ValidProfile.on_profile,
      ``Preliminary.Exchange.ValidProfile.off_profile,
      ``Preliminary.Exchange.profile_zero,
      ``Preliminary.Exchange.profile_active,
      ``Preliminary.Exchange.levelHi_ratio,
      ``Preliminary.Exchange.split_window,
      ``Preliminary.Exchange.ProfilePlane.norm_sq,
      ``Preliminary.Exchange.HasProfileSplit.estimates,
      ``Preliminary.Exchange.ProjectiveInterpolation.segment_estimates_of_geometry,
      ``Preliminary.Exchange.LevelSystem.unitValue_zero,
      ``Preliminary.Exchange.LevelSystem.unitValue_eq,
      ``Preliminary.Exchange.LevelSystem.split_pair_external,
      ``Preliminary.Exchange.ProjectiveInterpolation.segment_estimates_of_represents,
      ``Preliminary.Exchange.ProjectiveInterpolation.single_exchange_of_profile_geometry,
      ``Preliminary.Exchange.ValidProfile.integrable_product,
      ``Preliminary.Exchange.ProfileDirection.point_zero,
      ``Preliminary.Exchange.ProfileDirection.dist_sq,
      ``Preliminary.Exchange.ProfileDirection.point_smul,
      ``Preliminary.Exchange.ProfileDirection.point_add,
      ``Preliminary.Exchange.ProfileDirection.range_cone,
      ``Preliminary.Exchange.ProfileDirection.plane,
      ``Preliminary.Exchange.ProjectiveInterpolation.inner_eq_of_opposite,
      ``Preliminary.Exchange.ProjectiveInterpolation.interpolate_orthogonal,
      ``Preliminary.Exchange.ProjectiveInterpolation.interpolate_shift,
      ``Preliminary.Exchange.BaseDirections.box,
      ``Preliminary.Exchange.BaseDirections.shift,
      ``Preliminary.Exchange.BaseDirections.box_assoc,
      ``Preliminary.Exchange.BaseDirections.dist_shift,
      ``Preliminary.Exchange.BaseDirections.combine,
      ``Preliminary.Exchange.BaseDirections.pair_base,
      ``Preliminary.Exchange.BaseDirections.norm_shift,
      ``Preliminary.Exchange.BaseDirections.interpolate_mem,
      ``Preliminary.Exchange.BaseDirections.interpolate_shift,
      ``Preliminary.Exchange.HasProfileSplit.of_base,
      ``Preliminary.Exchange.ResponseBound.valid,
      ``Preliminary.Exchange.ScalarResponse.common_bound,
      ``Preliminary.Exchange.ScalarResponse.extra_bound,
      ``Preliminary.Exchange.ScalarResponse.split_at,
      ``Preliminary.Exchange.ProfileDirection.point_congr,
      ``Preliminary.Exchange.ProjectiveInterpolation.dist_sq_le,
      ``Preliminary.Exchange.ProjectiveInterpolation.tendsto_interpolate,
      ``Preliminary.Exchange.exists_active_approximation,
      ``Preliminary.Exchange.ProfileDirection.point_limit,
      ``Preliminary.Exchange.split_by_approximation,
      ``Preliminary.Exchange.ProjectiveInterpolation.split_of_indicators,
      ``Preliminary.Exchange.IndicatorFrame.slide,
      ``Preliminary.Exchange.DualSlice.opposite,
      ``Preliminary.Exchange.DualSlice.midpoint_eq,
      ``Preliminary.Exchange.DualSlice.midpoint_shift,
      ``Preliminary.Exchange.DualSlice.midpoint_shift_inverse,
      ``Preliminary.Exchange.DualSlice.midpoint_opposite,
      ``Preliminary.Exchange.DualSlice.decompose,
      ``Preliminary.Exchange.DualSlice.frame,
      ``Preliminary.Exchange.DualSlice.frame_centered,
      ``Preliminary.Exchange.IndicatorFrame.uncenter,
      ``Preliminary.Exchange.IndicatorFrame.centered_opposite,
      ``Preliminary.Exchange.IndicatorFrame.disjoint,
      ``Preliminary.Exchange.ProjectiveInterpolation.indicator_of_centered,
      ``Preliminary.Exchange.ProjectiveInterpolation.split_of_centered,
      ``Preliminary.Exchange.split_by_steps,
      ``Preliminary.Exchange.ProfileDirection.same_norm,
      ``Preliminary.Exchange.IndicatorFrame.axis_geometry,
      ``Preliminary.Exchange.IndicatorFrame.centered_geometry,
      ``Preliminary.Exchange.IndicatorFrame.axis_nonneg,
      ``Preliminary.Exchange.ProjectiveInterpolation.sharp_dist,
      ``Preliminary.Exchange.ProjectiveInterpolation.triple_probe,
      ``Preliminary.Exchange.ProjectiveInterpolation.weighted_probe,
      ``Preliminary.Exchange.ProjectiveInterpolation.slice_test,
      ``Preliminary.Exchange.ProjectiveInterpolation.profile_at_threshold,
      ``Preliminary.Exchange.ProjectiveInterpolation.threshold_of_centered,
      ``Preliminary.Exchange.ProjectiveInterpolation.dist_axis_le,
      ``Preliminary.Exchange.ProjectiveInterpolation.identify_profile,
      ``Preliminary.Exchange.ProjectiveInterpolation.test_zero,
      ``Preliminary.Exchange.ProjectiveInterpolation.test_add,
      ``Preliminary.Exchange.ProjectiveInterpolation.test_indicator,
      ``Preliminary.Exchange.ProjectiveInterpolation.split_of_threshold,
      ``Preliminary.Exchange.ProjectiveInterpolation.TransferLaw,
      ``Preliminary.Exchange.ProjectiveInterpolation.TransferError,
      ``Preliminary.Exchange.ProjectiveInterpolation.TransferLaw.of_errors,
      ``Preliminary.Exchange.ProjectiveInterpolation.TransferLaw.approx,
      ``Preliminary.Exchange.ProjectiveInterpolation.TransferError.descend,
      ``Preliminary.Exchange.ProjectiveInterpolation.TransferLaw.restrict,
      ``Preliminary.Exchange.ProjectiveInterpolation.response_mul_prime_pow,
      ``Preliminary.Exchange.ProjectiveInterpolation.TransferLaw.rescale,
      ``Preliminary.Exchange.ProjectiveInterpolation.TransferLaw.of_scaled_families,
      ``Preliminary.Exchange.ProjectiveInterpolation.TransferError.of_extension,
      ``Preliminary.Exchange.ProjectiveInterpolation.tripleBackground,
      ``Preliminary.Exchange.ProjectiveInterpolation.mem_tripleBackground,
      ``Preliminary.Exchange.ProjectiveInterpolation.centered_of_errors,
      ``Preliminary.Exchange.ProjectiveInterpolation.half_mesh_error,
      ``Preliminary.Exchange.ProjectiveInterpolation.TransferLaw.three_fixed,
      ``Preliminary.Exchange.ProjectiveInterpolation.TransferLaw.of_reference_steps,
      ``Preliminary.Exchange.ProjectiveInterpolation.inner_le_left,
      ``Preliminary.Exchange.ProjectiveInterpolation.interpolate_firstMoment,
      ``Preliminary.Exchange.ProjectiveInterpolation.indicator_of_pairing,
      ``Preliminary.Exchange.ProjectiveInterpolation.PreservesSteps,
      ``Preliminary.Exchange.ProjectiveInterpolation.interpolate_const,
      ``Preliminary.Exchange.ProjectiveInterpolation.interpolate_bounded,
      ``Preliminary.Exchange.ProjectiveInterpolation.quotient_bounded,
      ``Preliminary.Exchange.ProjectiveInterpolation.QuotientOrder,
      ``Preliminary.Exchange.ProjectiveInterpolation.quotient_interpolate_sq,
      ``Preliminary.Exchange.ProjectiveInterpolation.exists_truncate_sum,
      ``Preliminary.Exchange.ProjectiveInterpolation.quotient_contract,
      ``Preliminary.Exchange.ProjectiveInterpolation.quotient_interpolate,
      ``Preliminary.Exchange.ProjectiveInterpolation.quotient_zero,
      ``Preliminary.Exchange.ProjectiveInterpolation.quotient_smul,
      ``Preliminary.Exchange.ProjectiveInterpolation.quotient_box,
      ``Preliminary.Exchange.ProjectiveInterpolation.quotient_pairing_limit,
      ``Preliminary.Exchange.ProjectiveInterpolation.interpolate_eq_of_quotients,
      ``Preliminary.Exchange.ProjectiveInterpolation.transfer_of_quotients,
      ``Preliminary.Exchange.HasProfileSplit.transport,
      ``Preliminary.Exchange.HasProfileSplit.of_threshold,
      ``Preliminary.Exchange.ProjectiveInterpolation.four_point_of_dense,
      ``Preliminary.Exchange.ProjectiveInterpolation.four_point_at_stage,
      ``Preliminary.Exchange.ProjectiveInterpolation.IntegralLevels,
      ``Preliminary.Exchange.ProjectiveInterpolation.step_of_offsets,
      ``Preliminary.Exchange.ProjectiveInterpolation.pair_at_stage,
      ``Preliminary.Exchange.ProjectiveInterpolation.pair_limit,
      ``Preliminary.Exchange.ProjectiveInterpolation.HasPairStages,
      ``Preliminary.Exchange.ProjectiveInterpolation.interpolate_pair,
      ``Preliminary.Exchange.ProjectiveInterpolation.pair_formula_of_stages,
      ``Preliminary.Exchange.ProjectiveInterpolation.clipRound,
      ``Preliminary.Exchange.ProjectiveInterpolation.integral_clipRound,
      ``Preliminary.Exchange.ProjectiveInterpolation.integerInput,
      ``Preliminary.Exchange.ProjectiveInterpolation.scaledInput,
      ``Preliminary.Exchange.ProjectiveInterpolation.scaledInput_error,
      ``Preliminary.Exchange.ProjectiveInterpolation.scaledInput_tendsto,
      ``Preliminary.Exchange.ProjectiveInterpolation.pair_stages_of_integer,
      ``Preliminary.Exchange.ProjectiveInterpolation.IntegralLevels.bounded,
      ``Preliminary.Exchange.ProjectiveInterpolation.IntegralLevels.firstMoment_sum,
      ``Preliminary.Exchange.ProjectiveInterpolation.moment_of_dimensions,
      ``Preliminary.Exchange.ProjectiveInterpolation.moment_of_hermite,
      ``Preliminary.Exchange.ScalarResponse.responseField,
      ``Preliminary.Exchange.ScalarResponse.split_of_field,
      ``Preliminary.Exchange.ProjectiveScore.score_frobenius,
      ``Preliminary.Exchange.ProjectiveScore.projectiveMap_frobenius,
      ``Preliminary.Exchange.ProjectiveScore.tendsto_roundedWeight,
      ``Preliminary.Exchange.ProjectiveScore.tendsto_frobenius_score,
      ``Preliminary.Exchange.ProjectiveScore.score_add_nonpos,
      ``Preliminary.Exchange.ProjectiveScore.projectiveMap_of_cross_eq,
      ``Preliminary.Exchange.ProjectiveScore.score_add_nonpos_of_map_ne,
      ``Preliminary.Exchange.ProjectiveScore.score_lipschitz,
      ``Preliminary.Exchange.ProjectiveScore.exists_basis,
      ``Preliminary.Exchange.ProjectiveScore.exists_nonnegative_maximizer,
      ``Preliminary.Exchange.ProjectiveScore.maxScore_scaled,
      ``Preliminary.Exchange.ProjectiveScore.exists_score_limit,
      ``Preliminary.Exchange.ProjectiveScore.exists_stable_map,
      ``Preliminary.Exchange.ProjectiveScore.exists_response,
      ``Preliminary.Exchange.ProjectiveScore.limitingGain_lipschitz,
      ``Preliminary.Exchange.ProjectiveScore.limitingMap_switch,
      ``Preliminary.Exchange.ProjectiveScore.response_mul_prime,
      ``Preliminary.Exchange.ProjectiveScore.positive_frobenius,
      ``Preliminary.Exchange.ProjectiveScore.gain_active,
      ``Preliminary.Exchange.ProjectiveScore.response,
      ``Preliminary.Exchange.ProjectiveScore.sum_agreement_le,
      ``Preliminary.Exchange.ProjectiveScore.extract_frobenius,
      ``Preliminary.Exchange.ProjectiveScore.score_le_or_frobenius,
      ``Preliminary.Exchange.ProjectiveScore.gain_three_upper_interval,
      ``Preliminary.Exchange.ProjectiveScore.gain_outside_windows,
      ``Preliminary.Exchange.ProjectiveScore.exists_positive_representative,
      ``Preliminary.Selection.shearMap_surjective, ``Preliminary.Selection.depthOf_lt,
      ``Preliminary.Selection.shearMap_apply_shift,
      ``Preliminary.chosen_relation_transfer, ``Preliminary.chosen_factor_transfer,
      ``Preliminary.chosen_copy_transfer, ``UniformTransfer.terminalAt_iff,
      ``UniformTransfer.squareEnvelope_eq, ``UniformTransfer.vanishing_transfer_holds] do
    let axioms ← Lean.collectAxioms decl
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "{decl} depends on unexpected axioms {unexpected}"
    Lean.logInfo m!"{decl} uses {axioms}"
"""

COMPARE_WEIGHTS = """
open w439130.w286904

example : w930770 := WeightedCount.mean_lower_bound
example : w888298 := WeightedCount.tail_bound
example : w305050 := WeightedCount.excess_of_tail
example : w251090 := WeightedCount.dimension_of_mean_and_excess
example : w430389 := WeightedCount.weighted_dimension_bound
example : w576128 := WeightedCount.certificate_scale_balance
example : w387725 := WeightedCount.Support.polynomial_of_dimension
example : w380513 := WeightedCount.Support.frame_weights
example : w362693 := WeightedCount.Support.substitution_support
example : w811957 := WeightedCount.polynomial_with_support
example : w441839 := Auxiliary.support_to_divisibility
example : w397761 := Auxiliary.derivative_divisibility
example : w260038 := Auxiliary.support_to_vanishing
example : w506519 := Auxiliary.auxiliary_polynomial
example : w917105 := Certificates.family_from_elimination
example : w439130.w564828.w265599 := Certificates.certificate_of_elimination
example : w439130.w846084.w711835 → w439130.w564828.w834351 := Certificates.certificate_from_balance
example : w439130.w846084.w711835 → w439130.w616844 4 w671148 w995894 :=
  Certificates.certificates_of_elimination

example : w439130.w564828.w475321 := factorization_data
example : w439130.w564828.w881079 := WeightedPoint.polynomial_bounds
example : w439130.w564828.w232470 := WeightedPoint.point_and_weights_of_factorization
example : w439130.w564828.w177155 := WeightedPoint.point_and_weights
-- Compare the recursive definitions before evaluating either recursion.
set_option smartUnfolding false in
example : @w439130.null = @WeightedPoint.nullFiltration := rfl
set_option smartUnfolding false in
example : @w439130.v285448 = @PrimeSelection WeightedPoint.terminalVanishing := rfl
example : w439130.w564828.w001040 := WeightedPoint.radical_bound_of_membership
example : w439130.w564828.w747859 → w439130.w564828.w466079 := WeightedPoint.radical_bound

example : w439130.w564828.w898583 := Membership.factors
example : w439130.w564828.w996287 := Membership.first_stage
example : w439130.w564828.w747859 := Membership.second_stage
example : w439130.w564828.w466079 := Membership.radical_bound_from_certificate
-- Compare each membership predicate and reduction with the original directly.
example : @w439130.w564828.w392405 = @Membership.embedTwoVariables := rfl
example : w439130.w564828.w909268 = Membership.WeightTransferSpec := rfl
example : w439130.w564828.w596553 = Membership.FactorSubstitution := rfl
example : w439130.w564828.w141026 = Membership.SubstitutionWeightBounds := rfl
example : w439130.w564828.w898583 = Membership.FactorMembership := rfl
example : w439130.w564828.w996287 = Membership.FirstStageMembership := rfl
example : w439130.w564828.w650546 = Membership.FactorMembershipReduction := rfl
example : w439130.w564828.w167634 = Membership.FirstStageImplication := rfl
example : w439130.w564828.w257367 = Membership.SecondStageReduction := rfl
example : w439130.w564828.w909268 := Membership.weight_transfer
example : w439130.w564828.w596553 := Membership.coordinate_substitution
example : w439130.w564828.w141026 := Membership.substitution_weights
example : w439130.w564828.w650546 := Membership.factor_membership
example : w439130.w564828.w167634 := Membership.first_stage_membership
example : w439130.w564828.w257367 := Membership.second_stage_membership
"""

COMPARE_ABC = """
set_option smartUnfolding false in
example : AbcInequalityRationals.AbcStatement.naturalRadical = naturalRadical ∧
    AbcInequalityRationals.AbcStatement.NaturalInequalityAt = NaturalInequalityAt ∧
    AbcInequalityRationals.AbcStatement.tower = tower ∧
    AbcInequalityRationals.AbcStatement.AbcInequality = AbcInequality ∧
    AbcInequalityRationals.Statement = AbcInequality :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example (V : PrimeVanishing) {cert : Certificate}
    (build : CertificateFromBalance cert)
    (deduce : LogBoundFromCertificate cert (PrimeSelection V))
    (uniform : UniformFiniteBound (PrimeSelection V) (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_prime_selection V build deduce uniform

example (V : PrimeVanishing) (eliminate : w439130.w846084.w711835)
    (deduce : LogBoundFromCertificate w439130.w564828.w838412 (PrimeSelection V))
    (uniform : UniformFiniteBound (PrimeSelection V) (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination V eliminate deduce uniform

set_option smartUnfolding false in
example (eliminate : w439130.w846084.w711835) (member : w439130.w564828.w747859)
    (uniform : UniformFiniteBound w439130.v285448 (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_second_stage eliminate member uniform

set_option smartUnfolding false in
example (eliminate : w439130.w846084.w711835)
    (uniform : UniformFiniteBound w439130.v285448 (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination_and_selection eliminate uniform

set_option smartUnfolding false in
example (uniform : UniformFiniteBound w439130.v285448 (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_selection uniform

set_option smartUnfolding false in
example (eliminate : w439130.w846084.w711835) (first : w439130.w564828.w996287)
    (uniform : UniformFiniteBound w439130.v285448 (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_first_stage eliminate first uniform
"""


@cache
def project_sources(directory):
    """Load project 11 once, with one sequential pass over each of the two archives."""
    rows = (row for row in inventory.indexed_rows() if row["project"] == "project-11")
    return {row["module"]: source for row, source in inventory.verified_sources(directory, rows)}


@cache
def read_source(directory, module):
    try:
        return project_sources(directory)[module].decode("utf-8")
    except KeyError:
        raise SystemExit(f"Unknown module project-11 {module}") from None


def original(directory, module, *ranges):
    """Select inclusive source lines. Keep the original line numbers for the map."""
    source = read_source(directory, module)
    if not ranges:
        return source
    lines = source.splitlines(keepends=True)
    return "".join("".join(lines[start - 1:end]) for start, end in ranges)


def coordinate_definitions(directory):
    """Shared definitions of the variables, derivatives and three test points."""
    return "\n".join([
        original(directory, "P.M36453", (7, 41), (43, 95), (106, 106)),
        original(directory, "P.M41727", (11, 11), (106, 106), (172, 172)),
        original(directory, "P.M57832", (12, 12), (20, 21), (138, 138)),
        original(directory, "P.M01690", (8, 31), (277, 277)),
    ])


def certificate_definitions(directory):
    """Original derivative ideal, lift, degree bound, elimination and family predicates."""
    return "\n".join([
        original(directory, "P.M28689", (8, 14), (66, 66)),
        original(directory, "P.M58801", (9, 12), (17, 18), (162, 162)),
        original(directory, "P.M18430", (3, 7), (13, 23), (34, 39), (47, 47)),
        original(directory, "P.M95527", (10, 10)),
        "open w357961.w560388.w846893 MvPolynomial",
        original(directory, "P.M95527", (57, 60), (106, 106)),
        original(directory, "P.M98778", (6, 7), (14, 14), (24, 24)),
    ])


def abc_certificate(directory):
    """Original certificate, prime selection and arithmetic implication for rational abc."""
    return "\n".join([
        original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
        original(directory, "P.M71087", (5, 5), (9, 9), (38, 38)),
        original(directory, "P.M56484", (9, 10), (13, 13), (78, 101), (121, 121)),
        original(directory, "P.M41697", (8, 117)),
    ])


def elimination_comparisons(directory):
    """Compare individual inputs to elimination, without assuming elimination itself."""
    return "\n".join([
        original(directory, "P.M90124", (3, 8), (10, 12), (14, 34), (36, 40), (42, 46), (78, 87), (89, 90), (92, 95), (99, 100), (102, 102)),
        original(directory, "P.M00775", (6, 10), (15, 20), (22, 26), (34, 41), (43, 46), (58, 62), (64, 68), (70, 81), (86, 86), (90, 91), (108, 108)),
        original(directory, "P.M72643").removeprefix("import Mathlib\n"),
        "namespace w357961.w560388.w846893\nopen MvPolynomial",
        original(directory, "P.M44118", (12, 12)),
        original(directory, "P.M44118", (233, 234)).replace("theorem w308340", "example").strip().removesuffix("by")
            + " RationalAbcReading.Elimination.derivative_map_ringHom f I Q",
        "end w357961.w560388.w846893",
        "open MvPolynomial",
        original(directory, "P.M04901", (6, 7), (10, 10), (89, 93), (188, 188)),
        # Compare original theorem headers, not the archived proof bodies.
        "section",
        original(directory, "P.M19582", (13, 13)),
        original(directory, "P.M19582", (15, 15)).replace("theorem w453686", "example").strip()
            + " RationalAbcReading.Elimination.finite_weight_sublevel hw T",
        original(directory, "P.M19582", (18, 20)).replace("theorem w574760", "example").strip().removesuffix("by")
            + " RationalAbcReading.Elimination.weighted_simplex_lower_bound hw hT",
        original(directory, "P.M19582", (26, 28)).replace("theorem v708517", "example").strip().removesuffix("by")
            + " RationalAbcReading.Elimination.weighted_simplex_upper_bound hw hT",
        "end",
        """
section
open w439130.w846084 RationalAbcReading.Elimination

example : @w048531 = @WeightedFiltration := rfl
example : @w781955 = @filtration_mono := rfl
example : @w475428 = @filtration_mul := rfl
example : @w938092 = @generators_le_filtration := rfl
example : @w418502 = @map_mem_filtration := rfl
example : @w063794 = @monic_relation_of_filtration := rfl

example : @v834387 = @DependenceBound := rfl
example : w898168 = PolynomialDependence := rfl
example : w068381 = SubspaceReduction := rfl
example : @w755146 = @BoxGenerators := rfl
example : w784897 = UniqueBoxRemainder := rfl
example : @w635421 = @NestedWeightBound := rfl
example : w708594 = WeightedRemainderBound := rfl
example : w212733 = DivisorPreservesSupport := rfl
example : w864461 = EliminateVariableFromPair := rfl
example : v760493 = IdealPowerGeneratorBound := rfl
example : w708268 = IdealPowerReduction := rfl
example : w805746 = IdealPowerDescent := rfl
example : w917975 = IdealPowerDescentFromReduction := rfl
example : @w379328 = @DerivativesInIdeal := rfl
example : w247159 = IdealPowerDerivativeBound := rfl
example : w144530 = ProductWeightExtremes := rfl

example : w898168 := polynomial_dependence
example : w068381 := reduce_subspace_preserving_image
example : w784897 := unique_box_remainder
example : w708594 := weighted_remainder_bound
example : w212733 := divisor_preserves_support
example : w864461 := eliminate_variable_from_pair
example : w708268 := reduce_ideal_powers
example : w917975 := descend_from_ideal_power
example : w805746 := ideal_power_descent
example : w247159 := ideal_power_derivative_bound
example : w144530 := product_weight_extremes
example : w457580 = IrreducibleFactorCriterion := rfl
example : w451583 = IrreducibleFactorFromExtremes := rfl
example : w451583 := extract_irreducible_factor
example : w401401 = OneSlotGridVanishing := rfl
example : w401401 := one_slot_grid_vanishing
example : @w520191 = @slotEmbed := rfl
example : w289575 = SliceCommutesWithTranslation := rfl
example : w289575 := slice_commutes_with_translation
example : w892680 = gridBound := rfl
example : w756646 = GridZeroCriterion := rfl
example : w470843 = LevelZeroReduction := rfl
example : w180373 = OneSlotCriterionReduction := rfl
example : w180373 := one_slot_zero_criterion_of_reduction
example (reduce : w470843) : w756646 1 := one_slot_zero_criterion reduce
example : w280465 = MultislotCriterionReduction := rfl
example : w280465 := multislot_zero_criterion_of_one_slot
example (reduce : w470843) (d : ℕ) : w756646 d := multislot_zero_criterion reduce d
section
open w357961.w560388.w846893
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
example (y : w300491 p ι K) (I : v174850 dep) (Q : v129527 K dep) :
    v159054 dep K y (D p K I Q) = D p K I (v159054 dep K y Q) :=
  translate_derivative y I Q
example {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : v174850 dep) :
    v957260 p ω a ≤ v957260 p ω' a := RationalAbcReading.Membership.indexWeight_mono h a
variable [Fintype ι] [DecidableEq ι] {Q : v129527 K dep} {ω : ι → ℝ} {γ : ℝ}
example {I a : v174850 dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, v957260 p ω a = v957260 p ω b - v957260 p ω I :=
  RationalAbcReading.Certificates.weight_of_derivative_term ha ω
example {y : w300491 p ι K} (I : v174850 dep) (h : Q ∈ w084218 dep K y ω γ) :
    D p K I Q ∈ w084218 dep K y ω (γ - v957260 p ω I) :=
  derivative_vanishingAt I h
end
-- Compare the actual Frobenius-adjusted substitution, not just a name.
example (p n d : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (ι : Type) (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) ℤ) :
    w357961.w560388.w846893.w600693.w596062 p n K dep Ξ =
      gridSubstitution p n K dep Ξ := rfl

section
open w357961.w560388.w846893
open w357961.w560388.w846893.w600693
variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {K : Type} [CommRing K] [CharP K p]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {Ξ : ι → MvPolynomial (Fin d) ℤ}

example (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : v129527 K dep) :
    ev K _ (w664217 p K z) (ev K dep (w596062 p n K dep Ξ) R) =
      ev K dep (w664217 p K fun l => eval z (Ξ l)) R :=
  grid_substitution_eval hn z R
example (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (hΞ : ∀ l, (Ξ l).totalDegree ≤ e₀)
    {N : ℝ} {R : v129527 K dep} (hR : R ∈ w271546 p dep K 1 N) :
    ev K dep (w596062 p n K dep Ξ) R ∈ w271546 p _ K 1 (e₀ * N) :=
  grid_substitution_weight hn hΞ hR
end

example : @v696127 = @ClosedCoordinateSupport := rfl
example : w794885 = DerivativePreservesClosedSupport := rfl
example : w794885 := derivative_preserves_closed_support
example : @w548576 = @NaturalWeightBound := rfl
example : w479054 := by
  intro p _ K _ r n S hS
  obtain ⟨τ, hτ, hc⟩ := translation_on_complement p K r n S hS
  exact ⟨τ, ⟨hτ.base, hτ.lead, hτ.total⟩, hc⟩
example : w560482 = HomogeneousLiftFromLevelZero := rfl
example : w560482 := homogeneous_lift_from_level_zero
end
""",
    ])


def uniform_comparisons(directory):
    """Run after abc_certificate, reusing the integer height and Witt definitions."""
    # Turn the original pointwise theorem header into a proposition. Preserve
    # every binder, including the preliminary estimate at two arbitrary thresholds.
    header = original(directory, "P.M00169", (23, 27)).strip()
    if not header.startswith("theorem w126023 ") or not header.endswith(" := by") or header.count(") :\n") != 1:
        raise ValueError("Expected the project 11 pointwise transfer header")
    pointwise = header.removeprefix("theorem w126023 ").removesuffix(" := by").replace(") :\n", "),\n")
    return "\n".join([
        "section",
        original(directory, "P.M35199", (5, 6), (15, 31), (46, 46)),
        original(directory, "P.M44363", (10, 10)),
        "open MvPolynomial",
        original(directory, "P.M44363", (22, 36), (38, 38)),
        original(directory, "P.M09223", (18, 19), (21, 22), (32, 32), (35, 43), (60, 60)),
        # The full extended system, lines 8–85, for the proof of the pointwise transfer,
        # and the substitution data used to descend vanishing.
        original(directory, "P.M44798", (5, 5), (8, 87)),
        original(directory, "P.M69338", (6, 6), (8, 100)),
        "open w439130 w439130.E",
        "def originalPointwiseTransfer : Prop := ∀ " + pointwise,
        "section",
        original(directory, "P.M14996", (85, 92)).replace("theorem w900454", "example", 1),
        "  exact RationalAbcReading.UniformTransfer.extended_size_bounds hι hκ hφ hn hnk hs",
        "end",
        # The estimates used by the pointwise transfer, at their original types.
        "section",
        original(directory, "P.M14996", (85, 85), (100, 114)).replace("theorem w594641", "example", 1),
        "  exact RationalAbcReading.UniformTransfer.extended_input_bounds hι hκ hφ hn hnk hs w513829 hC hM w354958",
        "end",
        "section",
        original(directory, "P.M65297", (7, 7), (307, 315)).replace("theorem w163788", "example", 1),
        "  exact RationalAbcReading.UniformTransfer.extended_point_admissible hι hκ hφ hn hnk hs w513829 hQ hC hq",
        "    w768266 l",
        "end",
        "section",
        original(directory, "P.M21381", (178, 178), (272, 280)).replace("theorem w191178", "example", 1),
        "  exact RationalAbcReading.UniformTransfer.extended_relations_vanish hι hκ hφ hn hnk hs w513829 hQ hC hq",
        "    w768266 i",
        original(directory, "P.M21381", (288, 291)).replace("theorem w140996", "example", 1),
        "  exact RationalAbcReading.UniformTransfer.extendedPoint_factorSlot (n := n) (k := k)",
        "    (q := q) (J := J) z u hj f",
        "end",
        "section",
        original(directory, "P.M51915", (193, 194), (196, 198)).replace("theorem w838471", "example", 1),
        "  exact RationalAbcReading.UniformTransfer.substitution_omits_homogenizing_head",
        "    (s := s) (φ := φ) (p := p) k τ hn P",
        "end",
        "section",
        original(directory, "P.M69435", (9, 9), (158, 168)).replace("theorem w729798", "example", 1),
        "  exact RationalAbcReading.UniformTransfer.substitution_descent k hn J z u τ hpq E hP hz' h0",
        "end",
        "section",
        "open RationalAbcReading.UniformTransfer",
        "set_option smartUnfolding false",
        original(directory, "P.M20350", (25, 25), (27, 36)).replace("theorem w695963", "example", 1),
        "  exact vanishing_transfer stage_lift_holds substitution_descent hι hκ hφ hn hnk hs",
        "    w513829 hC p inferInstance hpq w225853",
        "end",
        original(directory, "P.M44798", (89, 89)),
        """
open RationalAbcReading RationalAbcReading.UniformTransfer
open w403962.w089526
set_option smartUnfolding false

example : @w439130.E.w093809 = @CompatibleRepresentative := rfl
example : @w439130.E.w157367 = @PreliminarySelection := rfl
example : w443265 = ExtendedVariables := rfl
example : w866719 = ExtendedRelations := rfl
example : w871630 = extendedSize := rfl
example : w439130.w564828.w935577 = squareEnvelope := rfl
example : w439130.w564828.w877623 = UniformFiniteBound := rfl
example : originalPointwiseTransfer = PointwiseTransfer := rfl
example (h : originalPointwiseTransfer) : w439130.w564828.w192611 := uniform_transfer h

example : @w439130.w949381.w776062 = @SelectionInput := rfl
example : @w189267 = @homogenizingVariable := rfl
example : @w829441 = @factorVariable := rfl
example : w283026 = weightDenominator := rfl
example : w776732 = weightSlack := rfl
example : @w445442 = @roundedWeight := rfl
example : @w940087 = @RationalAbcReading.UniformTransfer.maxWeight := rfl
example : @v089293 = @RationalAbcReading.UniformTransfer.homogenize := rfl
example : w534108 = unitWeight := rfl
example : w005506 = exponentScale := rfl
example : @w770292 = @factorDigits := rfl
example : @w330807 = @heightScale ∧ @w495231 = @factorSlot ∧ @w468229 = @extendedWeights ∧
    @w172225 = @extendedThreshold ∧ @w964840 = @extendedModulus ∧ @w797591 = @extendedPoint ∧
    @w706992 = @extendedExponents ∧ @w290052 = @extendedRelations :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
example (bounds : ExtendedInputBounds) (admissible : ExtendedPointAdmissible)
    (relations : ExtendedRelationsVanish) (transfer : VanishingTransfer) : originalPointwiseTransfer :=
  pointwise_transfer bounds admissible relations transfer
example : originalPointwiseTransfer := pointwise_transfer_holds
example : w439130.w564828.w192611 := uniform_transfer pointwise_transfer_holds
example (preliminary : UniformFiniteBound PreliminarySelection
    (amplifiedGrowth (scaledGrowth explicitGrowth))) :
    UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing) (heightEnvelope explicitGrowth) :=
  uniform_prime_selection pointwise_transfer_holds preliminary

example : @w629505 = @coordinateWeights ∧ @w727109 = @homogenizingCoordinate ∧
    @w931646 = @coordinateDegrees ∧ @w223043 = @weightedDegree ∧ @w746791 = @homogenizeToDegree ∧
    @w460771 = @homogenizeToStage ∧ @w385398 = @homogenizingTail ∧ @w658790 = @truncatedInversePower ∧
    @w824519 = @extendedSubstitution ∧ @w076313 = @stageDegreeBound ∧ @w630725 = @relationFamily ∧
    @w848890 = @liftedFactorPowers ∧ @w362266 = @extendedRelationFamily ∧
    @w305621 = @extendedFactorPowers :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
example : @w603586 = @weightedDegreeAtMost ∧ @w128963 = @weightedDegreeExact ∧
    @w295700 = @dehomogenize ∧ @w404526 = @factorCoordinateWeight ∧ @w860427 = @homogenizingPower ∧
    @w832543 = @specializedVariables ∧ @w108639 = @extendedDegreeBound :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end
""",
    ])


def stage_lift_comparisons(directory):
    """After terminal_comparisons, which replays the stage increment of
    P.M87160 lines 32–40 as Preliminary.newStage, check the statement of w310326."""
    return "\n".join([
        "section",
        "namespace w403962.w089526",
        original(directory, "P.M39741", (9, 9), (58, 59)),
        "set_option smartUnfolding false in",
        original(directory, "P.M39741", (60, 73)).replace("theorem w310326", "example", 1),
        "  exact RationalAbcReading.UniformTransfer.stage_lift hn hι hκ hφ hnk hs w513829 hC p hi hP",
        "end w403962.w089526",
        "end",
    ])


def preliminary_comparisons(directory):
    """After uniform_comparisons. Reuse the reading types for nominal rule records."""
    # The two renamed fields directly reference the corresponding reading records.
    # Keep the original local and uniform quantifiers, thresholds and inequalities.
    rules = original(directory, "P.M67108", (63, 68), (77, 84), (88, 90), (93, 94))
    rules = rules.replace(".v783589", ".All").replace(".v855993", ".WellFormed")
    rules = rules.replace("(.t r.z {f.ϖ} r.θ)", "(.atPoint r.z {f.ϖ} r.θ)")
    header = original(directory, "P.M86123", (121, 131)).strip()
    if not header.startswith("theorem w461425 ") or not header.endswith(" := by") or header.count(") :\n") != 1:
        raise ValueError("Expected the project 11 fixed-system reduction header")
    reduction = header.removeprefix("theorem w461425 ").removesuffix(" := by").replace(") :\n", "),\n")
    variables = original(directory, "P.M86123", (25, 25)).strip().removeprefix("variable ")
    return "\n".join([
        "section",
        "set_option smartUnfolding false",
        original(directory, "P.M35199", (5, 5), (9, 13), (46, 46)),
        original(directory, "P.M18430", (15, 15), (17, 18), (25, 32), (47, 47)),
        "namespace w439130.w846084",
        original(directory, "P.M00775", (92, 92)),
        "end w439130.w846084",
        original(directory, "P.M87160", (6, 8), (17, 25)),
        original(directory, "P.M09895", (16, 23), (38, 43), (114, 114)),
        original(directory, "P.M09223", (18, 18), (20, 20), (32, 32)),
        original(directory, "P.M67108", (5, 5), (10, 12), (14, 14)),
        """
open RationalAbcReading RationalAbcReading.Preliminary
open w439130 w439130.E w439130.w873140 w403962.v823908
open RationalAbcReading.LocalEstimate renaming LatticeExpression → w689164, Constraint → w667447
open RationalAbcReading.Preliminary renaming
  RuleSystem → w673368,
  sourceTest → v466245, AdmissibleData → w077423, LengthBounds → w877795,
  ThresholdAtLeast → w714560, Parameters → v074912, LocalBounds → w949130,
  Choices → w095908, stageSystem → w462499, vertexThreshold → w940986
""",
        rules,
        "def originalLocalReduction : Prop := ∀ " + variables + " " +
        reduction.replace(".v855993", ".WellFormed").replace("v074912.sz", "Parameters.sz")
        .replace("w600693", "ChosenGridExtension"),
        original(directory, "P.M86123", (170, 171)).replace("theorem w250139", "example", 1),
        "  exact scaled_error_le_slack hk hs",
        original(directory, "P.M86123", (194, 196)).replace("theorem w266498", "example", 1),
        "  exact iteration_cost_le_amplification hk a s n",
        """
example : w846084.w158538 = GridExtension := rfl
example : w846084.w556550 = RationalAbcReading.Elimination.GridExtensionReduction := rfl
example (h : RationalAbcReading.Elimination.GridSubstitutionVanishing) : w846084.w556550 :=
  RationalAbcReading.Elimination.grid_extension_of_vanishing_transport h
example : w846084.w556550 := RationalAbcReading.Elimination.grid_extension
example : w846084.w892680 = factorialGridBound := rfl
example : w600693 = GridExtension recursiveGridBound := rfl
example (h : RecursiveGrid.EliminationWitness) : w600693 :=
  recursive_grid_extension h
example : w600693 := recursive_grid_extension_holds
example : w004386 = slack := rfl
example : w310640 = gridOrder := rfl
example : w204082 = countFactor := rfl
example : w673512 = inputScale := rfl
example : w564828.w783123 = amplificationFactor := rfl
example : w262951 = amplifiedGrowth := rfl
example : w903476 = RuleInequalities := rfl
example : w123803 = LocalSelection := rfl
example : w522312 = Separated := rfl
example : w731778 = UniformLocalSelection := rfl
example : originalLocalReduction = LocalReduction := rfl
example : w035431 = PreliminaryTransfer := rfl
example (hRec : w600693) (hReduce : originalLocalReduction) : w035431 :=
  uniform_preliminary_selection hRec hReduce
end
""",
    ])


def fixed_comparisons(directory):
    """After preliminary_comparisons, reuse the same nominal records and stage system."""
    # Replay the original predicates for the discretization and data transfer.
    # Alias only the existing records, stage system, and their projection names.
    def excerpt(module, *ranges):
        text = original(directory, module, *ranges)
        return text.replace("v074912.sz", "Parameters.sz").replace(".v855993", ".WellFormed")

    variables = excerpt("P.M86123", (25, 25)).strip().removeprefix("variable ")
    header = excerpt("P.M86123", (67, 87)).strip()
    if not header.startswith("theorem w941036 ") or not header.endswith(" := by") or header.count(") :\n") != 1:
        raise ValueError("Expected the project 11 terminal vanishing header")
    terminal = header.removeprefix("theorem w941036 ").removesuffix(" := by").replace(") :\n", "),\n")
    return "\n".join([
        """
section
set_option smartUnfolding false
open scoped NNReal
open MvPolynomial RationalAbcReading.Preliminary
open w439130 w439130.E w439130.w949381
open RationalAbcReading.LocalEstimate renaming LatticeExpression → w689164, Constraint → w667447
open RationalAbcReading.Preliminary renaming
  Parameters → v074912, LocalBounds → w949130,
  AdmissibleData → w077423, LengthBounds → w877795, stageSystem → w462499
attribute [local instance] slotDecidableEq
""",
        excerpt("P.M09895", (10, 10), (25, 25), (31, 36), (46, 46), (48, 48), (53, 59),
                (85, 103), (113, 114)),
        excerpt("P.M87160", (6, 6), (29, 30), (42, 45)),
        "end w403962.v823908",
        excerpt("P.M58491", (6, 6), (9, 38)),
        excerpt("P.M71072", (5, 5), (16, 20), (28, 29), (42, 44), (49, 49), (104, 106)),
        excerpt("P.M65210", (6, 6), (12, 12), (90, 124), (170, 194)),
        "open w403962 w403962.v823908 w403962.w895625 w403962.w980814",
        excerpt("P.M67705", (59, 61)),
        "def originalTerminalReduction : Prop := ∀ " + variables + " " +
        terminal.replace("w600693", "ChosenGridExtension"),
        excerpt("P.M56978", (48, 59)).replace("theorem w602794", "example", 1),
        "  exact expanded_representative",
        """
example : @w193424 = @expandedPoint := rfl
example : @w061883 = @expandedNumerator := rfl
example : @w479237 = @expandedExponent := rfl
example : @w797570 = @CongruentPoints := rfl
example : w300359 = EvaluationBound := rfl
example : w300359 := evaluation_bound
example : @w778776 = @Approximates := rfl
example : @w706972 = @FactorBounds := rfl
example : @w492506 = @Discretization := rfl
example : @w101307 = @StageSystemsWellFormed := rfl
example : @w414963 = @SlotWeightBound := rfl
example : @w528266 = @Admissibility := rfl
example : originalTerminalReduction = TerminalReduction := rfl
example (h : originalTerminalReduction) : originalLocalReduction := fixed_reduction h

variable [v074912]
example : w492506 := discretize
example : w101307 := stage_systems_well_formed
example : w414963 := slot_weight_le_one
example : w528266 := expanded_admissibility
""",
        "section",
        excerpt("P.M86123", (25, 25)).replace("[v074912] ", ""),
        excerpt("P.M86123", (53, 55)).replace("theorem w745599", "example", 1),
        "  exact stage_separated hk he w938749 x",
        "end",
        "end",
    ])


def terminal_comparisons(directory):
    """After fixed_comparisons, replay the stage and product statements."""
    # The common language for the two readings consists of the nominal records,
    # constraints, their interpretation and the stage system on those records.
    def excerpt(module, *ranges):
        text = original(directory, module, *ranges)
        return (text.replace("v074912.sz", "Parameters.sz").replace("w600693", "ChosenGridExtension")
                .replace("w689164", "LatticeExpression").replace("w667447", "Constraint")
                .replace(".t ", ".atPoint ").replace("w465421", "truncatedConstraints"))

    return "\n".join([
        """
section
set_option smartUnfolding false
open scoped NNReal
open MvPolynomial RationalAbcReading.Preliminary RationalAbcReading.LocalEstimate
open w357961 w357961.w560388.w846893 w439130 w439130.E
open RationalAbcReading.Preliminary renaming
  Parameters → v074912, LocalBounds → w949130, LengthBounds → w877795,
  stageSystem → w462499, ruleTest → w988748
attribute [local instance] slotDecidableEq
""",
        excerpt("P.M09895", (10, 10), (27, 29), (55, 56), (61, 67), (85, 87), (105, 114)),
        excerpt("P.M87160", (6, 6), (27, 28), (32, 40)),
        "end w403962.v823908",
        excerpt("P.M65210", (6, 6), (12, 12), (126, 149)),
        "end w403962.w895625",
        "open w403962 w403962.v823908 w403962.w895625",
        """
example : @w692926 = @activeSlots := rfl
example : w273444 = cumulativeWeight := rfl
example : w001238 = stageMultiplicity := rfl
example : @w809312 = @originalCoordinate := rfl
example : @w928214 = @embedPolynomial := rfl
example : @w658734 = @newStage := rfl
example : @w075097 = @ProductExtension := rfl
example (products : ∀ [v074912], w075097) : originalTerminalReduction :=
  terminal_reduction products
example (products : ∀ [v074912], w075097) : originalLocalReduction :=
  fixed_reduction (terminal_reduction products)
""",
        excerpt("P.M67705", (71, 76), (164, 179)).replace("theorem w073883", "example", 1),
        """  exact rule_length_lt_one span hL hk hn hρ hu hp hN hy he w938749 w396452
    w727006 w350140 w328243 hR i
end
""",
    ])


def product_weight_comparisons(directory):
    """After terminal_comparisons, check both weight inputs to P.M13230."""
    return "\n".join([
        """
section
set_option smartUnfolding false
open scoped NNReal
open MvPolynomial RationalAbcReading.Preliminary
open w357961 w357961.w560388.w846893
open RationalAbcReading.Preliminary renaming Parameters → v074912
attribute [local instance] slotDecidableEq
""",
        original(directory, "P.M71072", (5, 5), (16, 16), (28, 29), (42, 42),
                 (45, 48), (51, 51), (61, 63), (104, 106)),
        original(directory, "P.M65210", (6, 6), (12, 12), (151, 164)).replace(
            "v074912.sz", "Parameters.sz"),
        "end w403962.w895625",
        original(directory, "P.M87160", (6, 6), (128, 140)),
        """
open w403962.v823908 w403962.w895625
example : @w629505 = @slotWeight := rfl
example : @w479210 = @restrictedWeight := rfl
example : @w066917 = @ProductCutoff := rfl
example [v074912] : w066917 := product_cutoff
example : w042320 = ProductWeights := rfl
example : w042320 := product_weights
end
""",
    ])


def product_comparisons(directory):
    """Replay both grids and the six transfer statements after product_weight_comparisons."""
    # Use the shared lattice expressions throughout. The two original predicates
    # for each branch should differ only by their choice of grid test.
    def excerpt(module, *ranges):
        text = original(directory, module, *ranges)
        return (text.replace("w439130.w949381.w465421", "truncatedConstraints")
                .replace("w439130.w667447", "Constraint").replace("w667447", "Constraint")
                .replace("w689164", "LatticeExpression").replace(".v350108", ".joinList")
                .replace(".t ", ".atPoint ").replace("v074912.w623496", "Parameters.grid")
                .replace("v074912.w521024", "Parameters.grid_le"))

    return "\n".join([
        """
section
set_option smartUnfolding false
open scoped NNReal
open MvPolynomial RationalAbcReading.Preliminary RationalAbcReading.LocalEstimate
open w357961 w357961.w560388.w846893 w439130
open RationalAbcReading.Preliminary renaming Parameters → v074912
attribute [local instance] slotDecidableEq
""",
        excerpt("P.M09895", (10, 10), (55, 56), (61, 62), (69, 85), (114, 114)),
        excerpt("P.M87160", (6, 6), (11, 15), (47, 126), (140, 140)),
        excerpt("P.M71072", (5, 5), (16, 16), (22, 26), (28, 29), (42, 42),
                (51, 59), (104, 106)),
        excerpt("P.M65210", (6, 6), (12, 12), (24, 88), (166, 168)),
        "end w403962.w895625",
        """
open w403962 w403962.w895625
example : @v823908.w140159 = @fullGridTest := rfl
example : @w140159 = @gridTest := rfl
example : @v823908.w534803 = @baseTest := rfl
example : @v823908.w736890 = @MeetsTest := rfl
example : @v823908.w005523 = @copyPolynomial := rfl
example : @v823908.w212192 = @copyDifference := rfl
example : v823908.w966416 = RelationTransfer fullTests := rfl
example : v823908.w819789 = FactorTransfer fullTests := rfl
example : v823908.w794577 = CopyTransfer fullTests := rfl
example [v074912] : w966416 = RelationTransfer chosenTests := rfl
example [v074912] : w819789 = FactorTransfer chosenTests := rfl
example [v074912] : w794577 = CopyTransfer chosenTests := rfl
example [v074912] : w579666 = ProductReduction := rfl
example [v074912] : w579666 := product_reduction
example [v074912] (r : v823908.w966416) (f : v823908.w819789) (c : v823908.w794577) :
    w075097 := product_extension r f c
example (r : v823908.w966416) (f : v823908.w819789) (c : v823908.w794577) :
    originalTerminalReduction := terminal_of_transfers r f c
example (r : v823908.w966416) (f : v823908.w819789) (c : v823908.w794577) :
    originalLocalReduction := fixed_reduction (terminal_of_transfers r f c)
end
""",
    ])


def full_transfer_comparisons():
    """Use the source declarations already replayed by product_comparisons."""
    return """
section
set_option smartUnfolding false
open RationalAbcReading.Preliminary w403962.v823908

example : w966416 := relation_transfer
example : w819789 := factor_transfer
example : w794577 := copy_transfer
example : originalTerminalReduction := terminal_vanishing
example : originalLocalReduction := local_reduction
example (hRec : w600693) : w035431 := preliminary_transfer_of_grid hRec
end
"""


def local_assembly_comparisons(directory):
    """Run after full_transfer_comparisons. Reuse its original grid and local predicates."""
    def scaling(*ranges):
        return (original(directory, "P.M56765", *ranges)
                .replace("w689164", "LatticeExpression").replace("w667447", "Constraint")
                .replace("w300223", "rescaleConstraint").replace("w673368", "RuleSystem")
                .replace("v922959", "Rule"))

    return "\n".join([
        """
namespace OriginalScaling
open RationalAbcReading RationalAbcReading.Preliminary RationalAbcReading.LocalEstimate
open w439130 w403962.v823908
open w439130.w873140 (w262951)
open w403962.w089526 (originalPointwiseTransfer)
set_option smartUnfolding false
""",
        # The repeated arithmetic definitions live in this private comparison namespace.
        original(directory, "P.M67108", (6, 9), (13, 13)),
        scaling((10, 17)),
        "end w731238",
        scaling((46, 46), (48, 48)),
        scaling((73, 77)).replace("theorem w106077", "example", 1),
        "  exact rescale_rule_inequalities he w681963 hF hη pos h",
        """
example : @w932840 = @rescaleRule := rfl
example : w405816 = rescaleSystem := rfl
example : w693083 = scaledGrowth := rfl
example : w761092 = heightEnvelope := rfl
example (D : LocalLengthModel) (hD : LocalLengthEstimate D) {L : ℕ → ℕ → ℕ} (hL : RawRuleEstimate D L) :
    w731778 (w693083 L) := uniform_local_selection D hD L hL
example (D : LocalLengthModel) (hD : LocalLengthEstimate D) {L : ℕ → ℕ → ℕ} (hL : RawRuleEstimate D L)
    (hRec : w600693) (hGrid : w846084.w158538 w846084.w892680) (bridge : originalPointwiseTransfer) :
    w564828.w877623 v285448 (w761092 L) :=
  uniform_prime_selection_of_rules D hD hL hRec hGrid bridge
example (eliminate : w439130.w846084.w711835) (D : LocalLengthModel) (hD : LocalLengthEstimate D)
    (hL : RawRuleEstimate D explicitGrowth) (hRec : w600693) (hGrid : w846084.w158538 w846084.w892680) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_grids_and_rules eliminate D hD hL hRec hGrid

set_option smartUnfolding false in
example (D : LocalLengthModel) (hD : LocalLengthEstimate D)
    (hL : RawRuleEstimate D explicitGrowth) (hRec : w600693) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_recursive_grid_and_rules D hD hL hRec

set_option smartUnfolding false in
example (D : LocalLengthModel) (hD : LocalLengthEstimate D)
    (hL : RawRuleEstimate D explicitGrowth) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_local_estimates D hD hL
end OriginalScaling
""",
    ])


def rule_sizes_comparisons(directory):
    """The original bounds use the same finite set and the same explicit growth function."""
    def header(module, start, stop, name):
        text = original(directory, module, (start, stop)).strip()
        if not text.startswith("theorem " + name + " ") or not text.endswith(" := by"):
            raise ValueError("Unexpected proof boundary for " + name)
        return text.replace("theorem " + name, "example", 1)

    return "\n".join([
        """
namespace OriginalSizes
open RationalAbcReading RationalAbcReading.Preliminary
set_option smartUnfolding false
""",
        original(directory, "P.M14276", (137, 142)),
        "example : w227886 = firstSize := rfl",
        "example : w799146 = requiredSizes := rfl",
        header("P.M58663", 54, 57, "w595403").replace("w799988", "ScaleBounds"),
        "  exact requiredSizes_bounds w619423 hQ hn ht",
        header("P.M77876", 35, 36, "w859533").replace("w403962.w847092", "orderCutoff"),
        "  exact log_le_scale hn hT w513829 h",
        """
example (D : LocalLengthModel) (C : ℕ → ℝ → ℝ → Finset ℝ → Prop)
    (build : SizeConstruction C) (select : SelectionFromSizes C D) :
    RawRuleEstimate D explicitGrowth := explicit_raw_rule_estimate C build select
end OriginalSizes
""",
    ])


def local_inputs(excerpt):
    """Elaborate the corresponding P.M57609 definitions beside this archived excerpt."""
    codes = set(re.findall(r"^def ([wv]\d+) ", excerpt, re.M))
    with (ROOT / "data/local-assembly.tsv").open(encoding="utf-8", newline="") as stream:
        rows = [row for row in csv.DictReader(stream, delimiter="\t")
                if row["source_module"] == "P.M57609" and row["source_name"].split(".")[-1] in codes]
    if not rows or len(rows) != len(codes):
        raise SystemExit("Incomplete comparison for local inputs")
    reading = (ROOT / "Integration/LocalEstimateInputs.lean").read_text(encoding="utf-8")
    blocks, pairs = [], []
    lines = reading.splitlines()
    for row in rows:
        start = int(row["reading_line"]) - 1
        if not lines[start].startswith("def " + row["reading_name"].split(".")[-1] + " "):
            raise SystemExit(f"Missing local input {row['reading_name']}")
        block = [lines[start]]
        for line in lines[start + 1:]:
            if line and not line[0].isspace():
                break
            block.append(line)
        blocks.append("\n".join(block))
        pairs.append(f"(`{row['source_name']}, `{row['reading_name']})")

    # Each replay supplies only a subset of the geometric dependencies.
    # Bring into scope just the names used by the selected definitions.
    body = "\n".join(blocks)
    used = set(re.findall(r"\b\w+\b", body))
    opens = ["open w439130 w439130.w873140 w357961"]
    for namespace, clause in re.findall(r"^open ([\w.]+) renaming (.*(?:\n  .*)*)", reading, re.M):
        aliases = [f"{code} → {name}" for code, name in re.findall(r"(\w+) → (\w+)", clause) if name in used]
        if aliases:
            opens.append(f"open {namespace} renaming " + ", ".join(aliases))
    if "Sub.w884235" in body:
        opens.append("open w357961.v747052")
    if "w207321" in used:
        opens.append("open w357961.w560388.w779380 (w207321)")
    if "ev" in used:
        opens.append("open w357961.w560388.w846893 (ev)")
    return "\n".join([
        excerpt, "namespace RationalAbcReading.Original", "open Filter MeasureTheory",
        "open scoped NNReal BigOperators", *opens, body, "end RationalAbcReading.Original",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def integration_proof(bridge):
    """Replay a bridge after supplying its original dependencies in the current environment."""
    text = (ROOT / f"Integration/{bridge}.lean").read_text(encoding="utf-8")
    return re.sub(r"^import [\w.]+\n", "", text, flags=re.M)


def local_estimate_comparisons(directory):
    """Keep both original records distinct and test the conversion at the assembly inputs."""
    # The four inequalities on s precede the prime-dependent conclusion.
    # Stop at this conjunction, keeping the order of the original quantifiers.
    prefix = original(directory, "P.M67108", (54, 56)).strip()
    if not prefix.startswith("def w779380 ") or not prefix.endswith("* s.N ∧"):
        raise ValueError("Expected the project 11 local parameter conditions")
    parameter_bounds = prefix.replace("def w779380 ", "def originalParameterBounds ", 1).removesuffix(" ∧")
    return "\n".join([
        original(directory, "P.M41727", (11, 11), (147, 156), (170, 172)),
        "section",
        "open MeasureTheory ProbabilityTheory",
        original(directory, "P.M31764", (11, 11), (17, 20), (22, 22), (25, 35),
                 (38, 40), (59, 59), (167, 167)),
        original(directory, "P.M29448", (12, 12), (15, 17), (84, 84)),
        original(directory, "P.M67108", (5, 8), (14, 14)),
        original(directory, "P.M31216", (13, 13)),
        "open w357961.w560388.w779380 (w478944)",
        "open w357961.w560388.w846893 (v973332)",
        original(directory, "P.M31216", (125, 136), (154, 154)),
        original(directory, "P.M57609", (6, 6)),
        "open w357961.w560388.w779380 (w478944)",
        "open w357961.w560388.w846893 (v973332)",
        "open w357961.w560388.w779380 (w733344 w957165)",
        local_inputs(original(directory, "P.M57609", (39, 50), (98, 101), (104, 104), (130, 130))),
        integration_proof("LocalParameters"),
        integration_proof("LocalGeometry"),
        """
section
open w439130.w873140 RationalAbcReading RationalAbcReading.LocalEstimate
open w357961.w560388 (w816080)
""",
        parameter_bounds,
        """
example : originalParameterBounds w885786 := by
  intro ι _ _ dep n c E hι hd hc hE
  obtain ⟨s, hA, hε, hN, hF, _⟩ := choose_local_parameters dep n c E hι hd hc hE
  exact ⟨⟨s.A, s.ε, s.A_pos, s.ε_pos⟩, hA, hε, hN, hF⟩

example : w879222 = logRadius := rfl
example : w885786 = auxiliaryHeight := rfl
example : @w132213 = @massLowerBound := rfl
example : w147890 = ExplicitHeightBounds := rfl
example : w147890 := Original.explicitHeightBounds
example : w344962 := Original.scaleInequalities
example : @w357961.w560388.w779380.w733344 = @gaussianPairs := rfl
example : @w357961.w560388.w779380.w957165 = @level := rfl
example : w735663 = SlabBound := rfl
example : w735663 := Original.slabMeasureBound
example : w693193 := Original.boxMeasureBounds
example : w756988 := Original.boxMeasureBounds Original.scaleInequalities
end
end
""",
    ])


def local_arithmetic_comparisons(directory):
    """Check the original lattice expressions on both sides of congruence transfer."""
    return "\n".join([
        original(directory, "P.M31764", (11, 11), (14, 14), (167, 167)),
        original(directory, "P.M41727", (11, 19), (26, 30), (104, 104), (172, 172)),
        original(directory, "P.M56484", (7, 9), (15, 17), (121, 121)),
        original(directory, "P.M35199", (3, 6)),
        "open w357961.w560388 (w689164)",
        original(directory, "P.M35199", (33, 46)),
        original(directory, "P.M38138", (8, 8)),
        "variable {ι : Type}",
        original(directory, "P.M38138", (48, 50)),
        "end w439130.G",
        original(directory, "P.M67108", (18, 18), (25, 26), (29, 31), (52, 52)),
        "end w439130.w873140",
        original(directory, "P.M31216", (13, 13), (15, 15)),
        "open w357961.w560388.w779380 (w646443)",
        "open w357961.w560388.w846893",
        "variable {ι : Type} [Fintype ι] [DecidableEq ι]",
        original(directory, "P.M31216", (114, 122), (154, 154)),
        original(directory, "P.M57609", (6, 6), (8, 8)),
        "open w357961.w560388.w779380 (w646443)",
        "open w357961.w560388.w846893",
        local_inputs(original(directory, "P.M57609", (91, 97), (130, 130))),
        # The representative of a point is compared modulo the kernel of π N.
        # Keep both duality records distinct and transfer all five fields.
        original(directory, "P.M62496", (7, 10), (14, 14), (18, 25), (34, 34), (44, 53)),
        "end w357961.w560388.w846893",
        original(directory, "P.M57609", (6, 6)),
        "open w357961",
        "open w357961.w560388.w779380 (w646443)",
        "open w357961.w560388.w846893",
        local_inputs(original(directory, "P.M57609", (76, 81), (130, 130))),
        integration_proof("TranslatedSpan"),
        integration_proof("LocalWords"),
        integration_proof("LocalArithmetic"),
    ])


def saturation_comparisons(directory):
    """Compare the original P.M19226 headers, without replaying theorem bodies."""
    module = "P.M19226"
    prefix = "RationalAbcReading.Elimination."
    def header(start, end, name, proof):
        text = original(directory, module, (start, end)).strip()
        begin = "theorem " + name + " "
        if not text.startswith(begin) or " := " not in text:
            raise ValueError("Unexpected P.M19226 header: " + name)
        return "example " + text[len(begin):].split(" := ", 1)[0] + " := " + prefix + proof

    # A separately declared structure would give a different type. Verify
    # the field declarations are textually identical after the sole rename.
    record = original(directory, module, (101, 104)).strip().replace(
        "structure w279396", "structure PolynomialDerivationPreservesDegree")
    reading = (ROOT / "RationalAbc/Elimination/SaturatedIterateDeterminant.lean").read_text(encoding="utf-8")
    if record not in reading:
        raise ValueError("P.M19226 operator record differs from the reading")
    return "\n".join([
        "namespace OriginalSaturatedIterates",
        "open Polynomial",
        original(directory, module, (9, 24)),
        "example : @v609327 = @" + prefix + "saturation := rfl",
        header(26, 26, "w654590", "le_saturation W"),
        header(28, 28, "w020735", "mem_saturation_of_smul ha h"),
        header(32, 33, "w149235", "exists_dependent_iterate v h"),
        header(53, 55, "w040407", "iterate_mem_saturation T hT hm k"),
        header(83, 84, "w569194", "card_le_of_mem_saturation hw h"),
        "end saturation",
        original(directory, module, (98, 99)),
        "abbrev w279396 (T : A[X] →+ A[X]) : Prop := " + prefix + "PolynomialDerivationPreservesDegree T",
        original(directory, module, (106, 106)),
        header(108, 108, "w279396.smul", "PolynomialDerivationPreservesDegree.smul h a"),
        header(112, 112, "w279396.v747483", "PolynomialDerivationPreservesDegree.natDegree_X_pow_le h k"),
        header(126, 126, "w279396.v951357", "PolynomialDerivationPreservesDegree.natDegree_le h f"),
        header(136, 136, "w279396.w872175", "PolynomialDerivationPreservesDegree.iterate_natDegree_le h f i"),
        header(141, 143, "w958239", "sum_smul_eq_coeff_matrix w573381 g"),
        header(150, 151, "w261480", "det_mem_iterate_span w573381"),
        original(directory, module, (163, 163)),
        header(165, 166, "w516070", "linearIndependent_derivative_iterates hf hp"),
        header(189, 190, "w279396.v548843", "PolynomialDerivationPreservesDegree.linearIndependent_iterates h hT hf hp"),
        header(199, 201, "w279396.v121621", "PolynomialDerivationPreservesDegree.det_ne_zero h hT hf hp"),
        "end polynomial",
        "end OriginalSaturatedIterates",
    ])


def coordinate_isolation_comparisons(directory):
    """Replay P.M64897 after coordinate_definitions, including the determinant proof."""
    with (ROOT / "data" / "elimination.tsv").open(encoding="utf-8") as stream:
        pairs = [(r["source_name"], r["reading_name"]) for r in csv.DictReader(stream, delimiter="\t")
                 if r["source_module"] == "P.M64897"]
    # The reading of line 99 no longer needs primality. Check the original
    # header by application instead of comparing two different binder lists.
    adapted = ("w357961.w560388.w846893.w425627.w636129",
               "RationalAbcReading.Elimination.monomial_mem_exactWeight_of_eq")
    pairs.remove(adapted)
    if len(pairs) != 18 or len(set(pairs)) != 18:
        raise ValueError("Expected 18 direct matches and one adaptation for P.M64897")
    return "\n".join([
        "section",
        original(directory, "P.M28137", (8, 11), (51, 51), (87, 88), (94, 100), (117, 120)),
        "end ring\nend w357961.w560388.w846893",
        original(directory, "P.M64897", (8, 135)),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(f"(`{a}, `{b})" for a, b in pairs)),
        original(directory, "P.M64897", (8, 9), (92, 92), (98, 98)),
        original(directory, "P.M64897", (99, 99)).replace("theorem w636129", "example").rstrip()
            + "\n  exact " + adapted[1] + " h c",
        "end w357961.w560388.w846893.w425627\nend",
    ])


def representation_comparisons(directory):
    """Apply the reading proofs at the archived headers after coordinate_definitions."""
    def at(module, first, last, proof):
        text = original(directory, module, (first, last)).strip()
        head, sep, body = text.partition(" :=")
        if not sep or not head.startswith("theorem ") or body.strip() not in {"", "by", "fun I hI => by"}:
            raise ValueError(f"Unexpected header at {module}:{first}")
        return "example " + head.split(" ", 2)[2] + " :=\n  " + proof

    # Preserve the private coefficient symmetry header, including all
    # section parameters. Resolve only the helper from its actual module.
    params = original(directory, "P.M44118", (12, 12)).strip().removeprefix("variable ")
    header = original(directory, "P.M44118", (199, 199)).strip()
    if not header.startswith("private theorem w303987 ") or not header.endswith(" := by"):
        raise ValueError("Expected the private coefficient symmetry header")
    header = header.removeprefix("private theorem w303987 ").removesuffix(" := by")
    binders, prop = header.rsplit(" : ", 1)
    return "\n".join([
        "section\nopen RationalAbcReading.Elimination",
        "namespace w357961.w560388.w846893\nopen MvPolynomial",
        f"def originalCoefficientSymmetry : Prop := ∀ {params} {binders}, {prop}",
        """
open Lean Meta in
run_meta do
  let n := mkPrivateNameCore `RationalAbc.Elimination.WittRepresentationConvolution
    `RationalAbcReading.Elimination.derivative_coefficient_symmetry
  let info ← getConstInfo n
  unless ← isDefEq info.type (mkConst ``originalCoefficientSymmetry) do
    throwError "Different coefficient symmetry statement for {n}"
""",
        original(directory, "P.M44118", (12, 12)),
        at("P.M44118", 228, 228, "witt_derivative_commute (p := p) (R₀ := K) I J"),
        "end w357961.w560388.w846893",
        # P.M81871. Include the shared span lemma, so all 12 declarations are covered.
        original(directory, "P.M81871", (7, 13)),
        "example (I J L : v174850 dep) : v081207 p I J L = integerDerivativeCoefficient p I J L := rfl",
        at("P.M81871", 15, 15, "monomial_derivative_integer_coefficient (p := p) (A := A) I J L"),
        at("P.M81871", 21, 21, "integer_derivative_coefficient_degree (p := p) h"),
        at("P.M81871", 26, 26, "integer_derivative_coefficient_symmetry (p := p) I J L"),
        at("P.M81871", 31, 32, "derivative_coeff_integer_sum (p := p) I J Q hs"),
        original(directory, "P.M81871", (42, 45)),
        at("P.M81871", 46, 47, "eval_polynomial_sum z Q hs"),
        at("P.M81871", 52, 53, "eval_monomial_map_family (B := B) (S := S) y I"),
        at("P.M81871", 56, 56, "eval_zero_family_constantCoeff (p := p) (S := S) Q"),
        at("P.M81871", 64, 66, "derivative_eigen_of_witt_multiplicativity (p := p) (T := T) h I"),
        at("P.M81871", 81, 82, "witt_multiplicativity_of_derivative_eigen (T := T) h x y"),
        "end points",
        at("P.M81871", 91, 93, "mul_mem_span_of_generators h hx hy"),
        at("P.M81871", 100, 102, "integer_derivative_sum_mem (p := p) (t := t) I J s h"),
        "end w357961.w560388.w846893.w769929",
        # P.M62496. Compare the values pointwise because the API rearranges
        # implicit binders. Transfer the original representation in both directions.
        original(directory, "P.M62496", (7, 10), (25, 38)),
        """
omit [DecidableEq ι] in
example (t : v174850 dep →₀ E) (y : w300491 p ι K) :
    val t y = operatorValue (p := p) (K := K) t y := rfl
example (t : v174850 dep →₀ E) (S : (ι → ℕ) → Prop) :
    w189907 p K t S = operatorDegreeSpan p K t S := rfl
omit [DecidableEq ι] in
private theorem representationEquiv (t : v174850 dep →₀ E) :
    w710721 p K t ↔ WittOperatorRepresentation p K t :=
  ⟨fun h => ⟨h.zero, h.add⟩, fun h => ⟨h.zero, h.add⟩⟩
end w357961.w560388.w846893
""",
        # P.M21505. Only the last three statements need the record conversion.
        original(directory, "P.M21505", (8, 13)),
        at("P.M21505", 14, 14, "polynomial_eq_of_witt_evaluations (p := p) (P := P) (Q := Q) h"),
        original(directory, "P.M21505", (25, 28)),
        "example (φ : Module.Dual K E) : w455305 t φ = dualCoefficientPolynomial t φ := rfl",
        at("P.M21505", 30, 30, "coeff_dualCoefficientPolynomial (t := t) φ I"),
        at("P.M21505", 38, 38, "support_dualCoefficientPolynomial (t := t) φ"),
        original(directory, "P.M21505", (42, 42)),
        at("P.M21505", 43, 43, "eval_dualCoefficientPolynomial (t := t) φ y"),
        at("P.M21505", 47, 47, "mapFamily_algebraMap_self y"),
        at("P.M21505", 52, 53, "exists_coefficient_polynomial t f hf h"),
        original(directory, "P.M21505", (65, 65)),
        at("P.M21505", 67, 68, "translate_dualCoefficientPolynomial ((representationEquiv (p := p) (K := K) t).mp h) φ y"),
        at("P.M21505", 73, 74, "derivative_dualCoefficientPolynomial ((representationEquiv (p := p) (K := K) t).mp h) φ J"),
        at("P.M21505", 79, 79, "operator_representation_convolution ((representationEquiv (p := p) (K := K) t).mp h) I J"),
        "end rep\nend w357961.w560388.w846893.w769929\nend",
    ])


def strict_operator_comparisons(directory):
    """Use the P.M62496 representation and its equivalence from representation_comparisons."""
    def at(module, start, end, proof, *, keep_name=False):
        text = original(directory, module, (start, end)).strip()
        head, sep, body = text.partition(" := ")
        if text.endswith(" where"):
            head = text.removesuffix(" where")
        elif not sep or body not in {"by", "rfl"}:
            raise ValueError(f"Unexpected header at {module}:{start}")
        if not keep_name:
            head = "example " + head.split(" ", 2)[2]
        return head + " :=\n  " + proof

    return "\n".join([
        "section\nopen RationalAbcReading.Elimination",
        original(directory, "P.M28137", (8, 11)),
        at("P.M28137", 73, 73, "finite_normalized_weight_sublevel (p := p) (dep := dep) γ",
           keep_name=True),
        "end w357961.w560388.w846893",
        original(directory, "P.M21505", (8, 11), (90, 91)),
        at("P.M21505", 93, 94, "derivative_weightBelow_one (p := p) I h"),
        # Retain these names to check the archived finite-support construction verbatim.
        at("P.M21505", 104, 104, "derivative_preserves_truncatedSpace (p := p) I Q h",
           keep_name=True),
        at("P.M21505", 110, 111, "derivative_zero_above_truncatedSpace (p := p) (I := I) hI h",
           keep_name=True),
        original(directory, "P.M21505", (118, 123)),
        "example : @v675756 = @strictDerivativeOperators := rfl",
        at("P.M21505", 125, 125, "strictDerivative_apply (p := p) I Q"),
        at("P.M21505", 127, 128, "strictDerivative_pow_apply (p := p) I k Q"),
        at("P.M21505", 133, 134, "strictOperatorValue_apply (p := p) y Q"),
        at("P.M21505", 143, 143,
           "(representationEquiv (p := p) (K := K) _).mpr (strict_operator_representation N)"),
        original(directory, "P.M21505", (147, 147)),
        at("P.M21505", 148, 148, "exists_truncatedSpace (p := p) Q"),
        "end regular\nend w357961.w560388.w846893.w769929",
        # Also exercise the two adjacent coefficient identities and span lemma
        # already used in the strict representation argument.
        original(directory, "P.M62172", (10, 25)),
        """
private theorem multiplicativeEquiv (F : v129527 A dep) :
    w190906 p F ↔ WittMultiplicativePolynomial p F :=
  ⟨fun h => ⟨h.zero, h.add⟩, fun h => ⟨h.zero, h.add⟩⟩
example (R : Type) [CommRing R] [Algebra R A] (w : ι → ℕ) :
    w322549 p R T w = coefficientDegreeSpan p R T w := rfl
""",
        at("P.M62172", 27, 27, "((multiplicativeEquiv (p := p) T).mp h).derivative_eigen I"),
        at("P.M62172", 30, 31,
           "WittMultiplicativePolynomial.mul_mem_coefficientDegreeSpan K "
           "((multiplicativeEquiv (p := p) T).mp h) hx hy"),
        at("P.M62172", 39, 40,
           "WittMultiplicativePolynomial.coeff_frobenius_shift hp "
           "((multiplicativeEquiv (p := p) T).mp h) l i s hi"),
        at("P.M62172", 48, 49,
           "WittMultiplicativePolynomial.coeff_top_frobenius_zero hp "
           "((multiplicativeEquiv (p := p) T).mp h) v w573381 hs"),
        original(directory, "P.M62172", (54, 56)),
        at("P.M62172", 58, 58, "((representationEquiv (p := p) (K := K) t).mp h).coefficients_commute I J"),
        at("P.M62172", 62, 63, "((representationEquiv (p := p) (K := K) t).mp h).mul_mem_operatorDegreeSpan hS hx hy"),
        at("P.M62172", 69, 71, """by
    obtain ⟨A, g, a, f, T, hf, hT, hcoeff, heval⟩ :=
      ((representationEquiv (p := p) (K := K) t).mp h).exists_multiplicative_polynomial
    exact ⟨A, g, a, f, T, hf, (multiplicativeEquiv (p := p) T).mpr hT, hcoeff, heval⟩"""),
        at("P.M62172", 91, 92, """by
    obtain ⟨t, ht, happ, hval⟩ := exists_strict_operator_representation (p := p) (dep := dep) (K := K) N
    exact ⟨t, (representationEquiv (p := p) (K := K) t).mpr ht, happ, hval⟩"""),
        at("P.M62172", 95, 97, "witt_derivative_prime_shift (p := p) (K := K) (dep := dep) l i s hi"),
        at("P.M62172", 106, 107, "derivative_pow_mem_slot_span (p := p) (K := K) I k"),
        "end w357961.w560388.w846893\nend",
    ])


def conjugated_coordinate_comparisons(directory):
    """Check all 13 P.M53441 declarations after coordinate_isolation_comparisons."""
    def at(start, end, proof):
        text = original(directory, "P.M53441", (start, end)).strip()
        head, sep, body = text.partition(" := ")
        if text.endswith(" where"):
            head = text.removesuffix(" where")
        elif not sep or body not in {"by", "rfl"}:
            raise ValueError(f"Unexpected P.M53441 header at line {start}")
        return "example " + head.split(" ", 2)[2] + " :=\n  " + proof

    return "\n".join([
        "section\nopen RationalAbcReading.Elimination",
        # Declare the actual P.M19226 operator predicate under its source name.
        # MvPolynomial is open elsewhere in the combined checker.
        re.sub(r"\bC\b", "Polynomial.C", original(directory, "P.M19226", (6, 7), (98, 104)))
            .replace("T X =", "T Polynomial.X ="),
        "end polynomial\nend w357961.w560388.w846893.w425627",
        original(directory, "P.M53441", (7, 13)),
        at(15, 16, "first_derivative_mul_commuted (p := p) x Q R"),
        original(directory, "P.M53441", (23, 23)),
        at(24, 25, "first_derivative_variable_mem_complement (p := p) (K := K) (y := y) hy x u"),
        at(32, 33, "first_derivative_mem_complement (p := p) (y := y) hy x ha"),
        at(42, 42, "first_derivative_top_eq_partial (p := p) (y := y) hy Q"),
        original(directory, "P.M53441", (54, 56)),
        "example : @conj = @conjugateCoordinateOperator := rfl",
        original(directory, "P.M53441", (58, 58)),
        at(59, 60, "conjugateCoordinateOperator_apply (y := y) E f"),
        original(directory, "P.M53441", (62, 62)),
        at(63, 64, "conjugateCoordinateOperator_iterate (y := y) E i Q"),
        at(69, 69, """by
    have h := conjugate_first_derivative (p := p) (K := K) (y := y) hy x
    exact ⟨h.mul, h.const, h.var⟩"""),
        at(75, 76, "derivative_pow_exactWeight_general (p := p) (ω := ω) h I i"),
        original(directory, "P.M53441", (83, 83)),
        at(84, 84, "top_coordWeight_eq_one (p := p) (y := y) hy"),
        at(87, 88, "indexWeight_eq_nsmul_slotDegree (p := p) (ω := ω) (I := I) (J := J) h"),
        original(directory, "P.M53441", (93, 95)),
        at(97, 98, "derivative_pow_mem_ideal_of_slot_span (p := p) I i h Q"),
        at(111, 112, "exists_preceding_derivative_power (p := p) (K := K) hy hy0"),
        "end w357961.w560388.w846893.w425627\nend",
        "section",
        original(directory, "P.M28689", (8, 12)),
        "example : @w652669 = @RationalAbcReading.Certificates.derivativeIdeal := rfl",
        original(directory, "P.M28689", (16, 19)).replace("theorem w542307", "example", 1)
            .replace("∈ supported K", "∈ MvPolynomial.supported K").strip().removesuffix("by")
            + " RationalAbcReading.Elimination.eliminate_top_coordinate_by_determinant hy hy0 hQ hγ hp",
        "end w357961.w560388.w846893\nend",
    ])


def multislot_comparisons(directory):
    """Check the private P.M58460 lemmas after the public elimination comparisons."""
    pairs = [
        ("w923489", "embed_injective"),
        ("w569072", "slotDegree_embed"),
        ("w456614", "slotDegree_off"),
        ("w792439", "unit_weight_sum"),
    ]
    return "\n".join([
        "section\nopen MvPolynomial Finsupp",
        original(directory, "P.M28137", (8, 11), (59, 60)).rstrip()
            + "\n  exact RationalAbcReading.Auxiliary.indexWeight_eq_sum (p := p) ω a",
        "end w357961.w560388.w846893",
        original(directory, "P.M58460", (6, 41)),
        "end w439130.w846084\nend",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(
            f"(`w439130.w846084.{a}, `RationalAbcReading.Elimination.{b})" for a, b in pairs)),
    ])


def omitted_coordinate_comparisons(directory):
    """Check all nine P.M82888 readings after coordinate_definitions."""
    def at(first, last, proof):
        text = original(directory, "P.M82888", (first, last)).strip()
        head, sep, body = text.partition(" :=")
        if not sep or not head.startswith("theorem ") or body.strip() not in {"by", ""}:
            raise ValueError(f"Unexpected P.M82888 header at line {first}")
        return "example " + head.split(" ", 2)[2] + " :=\n  " + proof

    return "\n".join([
        "section\nopen RationalAbcReading.Elimination",
        original(directory, "P.M82888", (7, 13)),
        at(15, 15, "supported_omit_iff_exponent_zero (Q := Q) (y := y)"),
        at(26, 27, "pderiv_preserves_omitted_coordinate h u"),
        at(35, 35, "pderiv_omitted_coordinate_zero h"),
        original(directory, "P.M82888", (38, 38)),
        at(39, 39, "dvd_exponent_of_pderiv_zero (p := p) h ha"),
        original(directory, "P.M82888", (47, 49)),
        at(51, 52, "first_derivative_preserves_omitted_top_coordinate (p := p) (y := y) hy v h"),
        at(61, 62, "first_derivative_omitted_top_coordinate_zero (p := p) (y := y) hy h"),
        at(74, 75, "first_derivative_level_power (p := p) (K := K) l h0 i hi"),
        at(80, 81, "exists_last_nonzero_iterate (K := K) (T := T) hx hn"),
        at(90, 93, "eliminate_slot_partials (p := p) (y := y) hy hQ hγ hs")
            .replace("w652669", "RationalAbcReading.Certificates.derivativeIdeal"),
        "end w357961.w560388.w846893.w846084\nend",
    ])


def level_zero_derivative_comparisons(directory):
    """Recreate the original nonzero-level-zero derivative predicate."""
    source = original(directory, "P.M00775", (48, 50))
    source = source.replace("w263877", "originalNonzeroLevelZeroDerivative")
    source = source.replace("v129527", "WittCoordinatePolynomial")
    source = source.replace("w158898", "constantDepth").replace("v973332", "WittCoordIdx")
    source = re.sub(r"\bD\b", "wittDerivative", source)
    return "\n".join([
        "section",
        "open MvPolynomial Finsupp RationalAbcReading.WeightedCount.Support",
        "open RationalAbcReading.Auxiliary RationalAbcReading.Certificates RationalAbcReading.Elimination",
        source,
        "example : originalNonzeroLevelZeroDerivative = NonzeroLevelZeroDerivative := rfl",
        original(directory, "P.M55106", (9, 10)).replace("private theorem w521263", "example")
            .strip().removesuffix("by") + " exists_frobenius_root_of_dvd_exponents F h",
        original(directory, "P.M55106", (22, 22)).replace("theorem w336557", "example")
            .replace("w263877", "originalNonzeroLevelZeroDerivative").strip().removesuffix("by")
            + " nonzero_level_zero_derivative",
        "end",
    ])


def negative_filtration_comparisons(directory):
    """Check P.M04901:36 and the translated filtration after coordinate_definitions."""
    # As in all_weights, share the filtration type only after checking its fields.
    record = original(directory, "Q.M32042", (17, 20)).replace("w560912", "Filtration")
    if record not in (ROOT / "RationalAbc/Weights/Filtration.lean").read_text(encoding="utf-8"):
        raise ValueError("The filtration structure differs from Q.M32042")
    # The reading of this private helper introduces K before the index type.
    header = original(directory, "P.M28137", (297, 298)).strip()
    if not header.startswith("private theorem w101100 ") or not header.endswith(" := by"):
        raise ValueError("Unexpected P.M28137 coefficient header")
    body = header.removeprefix("private theorem w101100 ").removesuffix(" := by")
    binders, prop = body.split(" :\n")
    return "\n".join([
        "section\nopen RationalAbcReading.Elimination RationalAbcReading.Membership",
        "namespace w548559",
        "abbrev w560912 (S : Type*) [CommRing S] := RationalAbcReading.WeightedCount.Support.Filtration S",
        original(directory, "Q.M32042", (35, 36)),
        "end w548559",
        original(directory, "Q.M18194", (7, 34), (230, 249), (325, 325)),
        original(directory, "P.M04901", (7, 13)),
        original(directory, "P.M04901", (36, 38)).replace("theorem w032307", "example").rstrip()
            + "\n  exact weight_of_aeval_difference (p := p) hm hγ hc hu P",
        "end w665400\nend w357961.w560388.w846893.w600693",
        original(directory, "P.M28137", (8, 11), (87, 88), (152, 152), (244, 245), (267, 272)),
        """
example (n : ℕ) (T : Finset ι) (y : w300491 p ι K) :
    w039200 dep K n T y = translatedNegativeDigitFiltration (dep := dep) (K := K) n T y := rfl
""",
        original(directory, "P.M28137", (279, 281)).replace("private theorem w793526", "example").rstrip()
            + "\n  exact digitWeight_eq (p := p) (dep := dep) n T l hj",
        original(directory, "P.M28137", (314, 316)).replace("theorem w651624", "example").rstrip()
            + "\n  exact translated_variable_weight (n := n) (dep := dep) T y l hm",
        "end ring\nend w357961.w560388.w846893",
        "namespace w357961.w560388.w846893\nopen MvPolynomial",
        "def originalDifferenceCoeff : Prop := ∀ {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] "
        + f"{{ι : Type}} {{dep : ι → ℕ}} {binders}, {prop}",
        """
open Lean Meta in
run_meta do
  let n := mkPrivateNameCore `RationalAbc.Elimination.NegativeDigitFiltration
    `RationalAbcReading.Elimination.translate_difference_coeff
  let info ← getConstInfo n
  unless ← isDefEq info.type (mkConst ``originalDifferenceCoeff) do
    throwError "Different translated coefficient statement for {n}"
end w357961.w560388.w846893
end
""",
    ])


def grid_transport_comparisons(directory):
    """After preliminary_comparisons, specialize P.M04901:151 to the grid application."""
    header = original(directory, "P.M04901", (151, 153)).strip()
    if not header.startswith("theorem w314584 ") or not header.endswith(" := by") or header.count(") :\n") != 1:
        raise ValueError("Unexpected P.M04901 vanishing header")
    prop = header.removeprefix("theorem w314584 ").removesuffix(" := by").replace(") :\n", "),\n")
    # Collect the section variables of P.M04901:10,89,95,112 in application order.
    # The archive uses a commutative ring. The grid extension only needs fields.
    return "\n".join([
        "section\nopen MvPolynomial RationalAbcReading.Elimination",
        "namespace w357961.w560388.w846893.w600693",
        """def originalGridVanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d n : ℕ) (K : Type) [CommRing K] [CharP K p]
    (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (Ξ : ι → MvPolynomial (Fin d) ℤ)
    """ + prop,
        """
example : originalGridVanishing := by
  intro p _ d n K _ _ ι _ _ dep Ξ
  exact grid_substitution_vanishing (Ξ := Ξ)

example (h : originalGridVanishing) : GridSubstitutionVanishing := by
  intro p _ d n K _ _ ι _ _ dep Ξ
  exact h p d n K ι dep Ξ
end w357961.w560388.w846893.w600693
end
""",
    ])


def lift_scale_comparisons(directory):
    """Test the arithmetic at the archived decay, count and total weight."""
    return "\n".join([
        "noncomputable section\nnamespace LiftScaleComparison",
        "open scoped NNReal\nopen RationalAbcReading.Lifts",
        original(directory, "P.M54950", (21, 23), (27, 27)),
        original(directory, "P.M19989", (11, 11)).replace("private theorem w727832", "example")
            .strip().removesuffix("by") + " (stepDecay_bounds ht).1",
        original(directory, "P.M19989", (18, 18)).replace("private theorem w750115", "example")
            + "  (stepDecay_bounds ht).2",
        """
example {t lam : ℝ} (ht : 4 ≤ t) (h : t ^ 20 ≤ lam) :
    ((w124642 t + 2 : ℕ) : ℝ) ≤ lam := scale_count_le_lam ht h

example (t : ℝ) : 1 ≤ ((w124642 t : ℝ) + 2) / (v333875 t : ℝ) ∧
    ((w124642 t : ℝ) + 2) / (v333875 t : ℝ) ≤ 2 := by
  simpa [v333875] using scale_count_ratio_bounds (w124642 t)
end LiftScaleComparison
end
""",
    ])


def metric_lifts_comparisons(directory):
    """Check both metric structures, then the geodesic, radial and half-scale declarations.

    P.M54950:47–48 restricts X to V.M.F. The last pair checks the stronger
    statement for any Hadamard cone, using the archived inequality verbatim.
    The original V and its filtration instances are outside this standalone test.
    """
    def source(module, *ranges):
        return original(directory, "P.M" + module, *ranges)

    # Compare nominally distinct structures in both directions. The equivalence
    # preserves the zero, scalar action and all three laws, in constructor order.
    structures = """
theorem sameHadamard (X : Type*) [MetricSpace X] : v767560 X ↔ HadamardSpace X := by
  exact ⟨fun h => @HadamardSpace.mk _ _ h.toCompleteSpace h.w323410,
    fun h => @v767560.mk _ _ h.toCompleteSpace h.exists_midpoint⟩

def sameCone (X : Type*) [MetricSpace X] : w903466 X ≃ MetricCone X where
  toFun h := @MetricCone.mk _ _ h.toZero h.toMulAction h.zero_smul' h.w889043 h.w373261
  invFun h := @w903466.mk _ _ h.toZero h.toMulAction h.zero_smul' h.dist_smul h.dist_smul_ray
  left_inv _ := rfl
  right_inv _ := rfl
"""
    # P.M03765 re-exports three lemmas from a separate development. Use only
    # the source signatures here, retaining the source's own geodesic definition.
    def wrapper(start, end, term):
        header = source("03765", (start, end)).strip()
        if not header.endswith(" :="):
            raise ValueError(f"Unexpected P.M03765:{start} wrapper")
        return header + "\n  HadamardSpace." + term

    spec = source("54950", (47, 48))
    model = "∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : w630197 p} (x y : V.M.F)"
    if spec.count(model) != 1:
        raise ValueError("Unexpected P.M54950:47 model quantifier")
    spec = spec.replace(model, "∀ {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (x y : X)")
    body = "\n".join([
        "section",
        source("27586", (10, 92)),
        "end",
        "section",
        source("08252", (15, 24)).replace("w372068.w685202", "w685202"),
        wrapper(27, 27, "dist_geodesic_left x y ht"),
        wrapper(29, 30, "dist_geodesic_right x y ht"),
        wrapper(32, 33, "eq_geodesic_of_dist_le ht h₁ h₂"),
        "end",
        "section",
        source("70436", (19, 23)).replace("v767560.mid", "mid"),
        "end",
        "section",
        source("50574", (14, 35), (51, 56), (64, 100)),
        "end",
        "section",
        source("40305", (11, 24)),
        "end",
        spec,
        source("75696", (8, 41)),
    ])
    # Only replace the two nominal classes and their projections, not any
    # definitions of distance, geodesics, polar pairing or the half-scale bound.
    for old, new in (("[w903466 X]", "[MetricCone X]"), ("[v767560 X]", "[HadamardSpace X]"),
                     ("v767560.w323410", "HadamardSpace.exists_midpoint"),
                     ("w889043", "MetricCone.dist_smul"), ("w373261", "MetricCone.dist_smul_ray"),
                     ("zero_smul'", "MetricCone.zero_smul'")):
        body = body.replace(old, new)

    pairs = {
        "HadamardSpace.": {
            "w092012": "Icc_subset_of_isClosed_midpoint", "w037192": "IsGeodesicPoint",
            "w037192.v528829": "IsGeodesicPoint.dist_left_le",
            "w037192.v400569": "IsGeodesicPoint.dist_right_le",
            "w037192.left": "IsGeodesicPoint.dist_left", "w037192.right": "IsGeodesicPoint.dist_right",
            "w037192.v930172": "IsGeodesicPoint.dist_eq", "w037192.mid": "IsGeodesicPoint.midpoint",
            "w357084": "isClosed_geodesicParams", "w685202": "exists_geodesic",
            "w838677": "exists_geodesic", "w281695": "geodesic", "mid": "mid",
            "w773463": "cn_inequality", "w525881": "dist_geodesic_left",
            "w038080": "dist_geodesic_right", "w626702": "eq_geodesic_of_dist_le",
        },
        "MetricCone.": {
            "w225675": "coneNorm", "w530770": "coneInner", "box": "box", "v171606": "smul_zero",
            "w603083": "coneNorm_nonneg", "w986523": "coneNorm_zero", "w889675": "coneNorm_smul",
            "w044525": "coneInner_comm", "w206583": "coneInner_self",
            "w087532": "coneInner_zero_right", "w468558": "coneInner_zero_left",
            "v758105": "dist_sq_eq", "w691653": "coneInner_smul_both",
            "w572884": "coneNorm_le_add_dist", "w415601": "coneInner_le_mul_coneNorm",
            "w470549": "geodesic_ray", "w976422": "geodesic_zero_left",
            "w882528": "mul_coneInner_le_smul", "w770873": "coneInner_smul_left_of_le_one",
            "w126598": "coneInner_smul_left", "w659468": "coneInner_smul_right",
        },
        "": {
            "w753329.w372533": "four_mul_dist_half_sq", "w753329.w768133": "dist_half_smul_le",
            "w753329": "HalfScaleDistance", "w775235": "half_scale_distance",
        },
    }
    base = "RationalAbcReading.Lifts."
    table = ",\n    ".join(f"(`{base}MetricArchive.{a}, `{base}{prefix}{b})"
                            for prefix, group in pairs.items() for a, b in group.items())
    return "\n".join([
        "noncomputable section\nnamespace RationalAbcReading.Lifts.MetricArchive",
        "open Set Filter Topology\nopen scoped NNReal",
        source("44698", (13, 15)), source("70436", (13, 16)), structures,
        body, "end RationalAbcReading.Lifts.MetricArchive\nend",
        CHECK_PAIRS.replace("PAIRS", table),
    ])


def size_construction_comparisons(directory):
    """Replay the two records over the selected arithmetic operations and compare every field."""
    witness = original(directory, "P.M32193", (14, 57), (75, 97))
    for old, new in [
        ("{A : v746865} (d : v622112 A)", "(A : ArithmeticData)"),
        ("{A : v746865} {d : v622112 A}", "{A : ArithmeticData}"),
        ("w361980 d", "w361980 A"), ("d.w339979", "A.heightBound"),
        ("A.M.F", "A.Global"), ("d.D", "A.degree"), ("A.w152852", "A.regular"),
        ("w904492.w327685", "A.stepBound"), ("A.w420401", "A.reduce"),
        ("w745122 (p := P) (A.res P) n", "ResidueFamily A.Ω (A.Fibre P) P n"),
        ("w131897", "A.Ω"), ("w080701.v339805", "A.integerSample"),
        ("w369767", "A.uniform"), ("w239044", "A.coupled"), ("dist (", "A.distance P ("),
        ("w560388.v307400", "A.exactFamily P"), ("w216828", "A.familyRules P"),
        ("w151421", "A.exchange P"), ("w004246", "interlaced"),
    ]:
        if old not in witness:
            raise ValueError(f"Missing arithmetic projection {old}")
        witness = witness.replace(old, new)

    target = (original(directory, "P.M12451", (13, 16))
              .replace("∀ {A : v746865} (d : v622112 A), d.w339979", "∀ A : ArithmeticData, A.heightBound")
              .replace("w403962.w847092", "orderCutoff").replace("v533259", "growthParameter")
              .replace("w403962.w361980 d", "SizeWitness A").replace("w403962.w222001", "WitnessBounds")
              .replace("w403962.w799988", "ScaleBounds").replace("S.w888671", "S.c₀"))
    return "\n".join([
        """
namespace OriginalSizeConstruction
open RationalAbcReading RationalAbcReading.Preliminary
open scoped NNReal
set_option smartUnfolding false
""",
        original(directory, "P.M48730", (57, 57)),
        original(directory, "P.M23956", (54, 55)),
        original(directory, "P.M70215", (8, 15)),
        "example : w578175 := primeWindow_lower",
        "example : w051220 := prune_primeWindow",
        original(directory, "P.M68397", (15, 17)),
        original(directory, "P.M83340", (28, 31)).replace("w080701.", ""),
        original(directory, "P.M27798", (14, 14), (36, 37)).replace("w080701.", ""),
        original(directory, "P.M11504", (21, 22)),
        "example : w757148 = levels := rfl",
        "example : w927159 = quadraticMass := rfl",
        "example : w394330 = linearMass := rfl",
        "example : w262536 = exactMass := rfl",
        "example : w207313 = exactLinearMass := rfl",
        witness,
        """
def asOriginal (S : SizeWitness A n) : w361980 A n :=
  ⟨S.c₀, S.height_bound, S.primes, S.minPrime, S.logCap, S.prime_bounds, S.lam, S.κ, S.κ₁,
    S.κ', S.mass_nonneg, S.comparisonError, S.ζ, S.ζ', S.family_rules, S.unit_invariant,
    S.isExact, S.comparison, S.exchangeError, S.exchange, S.sizes, S.sizes_nonneg, S.liftRadius,
    S.slopeLoss, S.degreeError, S.residueError, S.mismatch, S.lift, S.lift_spec, S.radius,
    S.degreeCap, S.η, S.radius_pos, S.eta_pos⟩

example (S : SizeWitness A n) (b : ℕ) (J t : ℝ) :
    w222001 (asOriginal S) b J t ↔ WitnessBounds S b J t :=
  ⟨fun h => ⟨h.w300989, h.w110781, h.w475238, h.w768481, h.w888671, h.lam, h.w001460,
    h.w199728, h.w249695, h.w854715, h.w355152, h.w192396, h.w262189, h.w954447, h.sizes,
    h.w128037, h.w710886, h.η⟩,
   fun h => ⟨h.count_lower, h.prime_range, h.minPrime, h.logCap, h.c₀, h.lam, h.mass,
    h.comparisonError, h.exchangeError, h.liftRadius, h.slopeLoss, h.degreeError,
    h.residueError, h.mismatch, h.sizes, h.radius, h.degreeCap, h.η⟩⟩
""",
        target,
        """
example : w086438 = (∀ A : ArithmeticData, A.heightBound 2000 → SizeConstruction (CertifiedSizes A)) :=
  rfl
example (hc : A.heightBound 2000) (supply : ArithmeticSupply A)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (sample : Sampling A) (lift : LevelLiftEstimate A)
    (first : FirstFamilyLaws A) (exchange : ExchangeLaw A) :
    SizeConstruction (CertifiedSizes A) :=
  size_construction hc supply degree_nn sample lift first exchange
end OriginalSizeConstruction
""",
    ])


def from_witness_comparisons(directory):
    """Replay numeric, exchange and rule statements using the shared reading types."""
    def theorem(module, start, end, proof, names=()):
        header = original(directory, module, (start, end)).rstrip()
        if not header.endswith(" := by"):
            raise ValueError(f"Unexpected theorem header {module}:{start}–{end}")
        for old, new in names:
            header = header.replace(old, new)
        return header.removesuffix(" by") + " " + proof

    names = (
        ("w439130.E.", ""), ("w439130.", ""), ("w541061.", ""),
        ("w673368", "RuleSystem"), ("v855993", "WellFormed"), ("w816080", "LocalParameters"),
        ("w077423", "AdmissibleData"), ("v922959", "Rule"), ("w793557", "Factor"),
        ("v023688", "integerLogHeight"), ("w689164", "LatticeExpression"),
        ("w667447", "Constraint"), ("w588642", "RankAtom"), ("w226221", "RankAtom"),
        ("w038599", "RuleSize"), ("v724991", "RuleSize"), ("w124215", "up"),
        ("v783589", "All"), ("v364617", "Bounded"), ("v732368", "Bounded"),
        ("w229208", "Allowed"), ("w231743", "Supported"), ("w756867", "leafCount"),
        ("v466245", "sourceTest"), (".t ", ".atPoint "), ("w919496.rel", "rel L.rank"),
        ("w899098", "cost"), ("w182208", "RankModel"),
        ("w991226", "SimultaneousRanks R"), ("w285098", "RawSelection D"),
    )

    def rules(module, *ranges):
        text = original(directory, module, *ranges)
        for old, new in names:
            text = text.replace(old, new)
        return text

    return "\n".join([
        """
namespace OriginalFromWitness
open scoped NNReal
open RationalAbcReading RationalAbcReading.LocalEstimate RationalAbcReading.Preliminary
open RationalAbcReading.Preliminary.Exchange RationalAbcReading.Preliminary.Selection
set_option smartUnfolding false

section ExchangePart
variable {n : ℕ} {σ : Type} [DecidableEq σ] {α γ : σ}
""",
        theorem("P.M72296", 57, 58, "split_interlaced h",
                (("w004246", "interlaced"), ("w117678", "spike"))),
        theorem("P.M72296", 251, 256, "decompose_exchange w713276 ha",
                (("w004246", "interlaced"), ("v296260", "weightedMoment"), ("w946033", "spread"),
                 ("lo η", "levelLo η"), ("v054334", "pairWeight"))),
        "end ExchangePart",
        theorem("P.M87647", 100, 102, "exchange_error_le hS w874352 hH"),
        "example {A : ArithmeticData} (model : LevelRealization A) : FirstFamilyLaws A ∧ ExchangeLaw A :=",
        "  ⟨model.first, model.exchange⟩",
        theorem("P.M21395", 26, 31, "transfer_inequality pl c a b a' b' γ R R' e δ hδ hc hR hab h"),
        theorem("P.M21395", 38, 44, "transfer_scaled pl c a b a' b' γ R D l₀ η e hl₀ hη hc hR hab h"),
        theorem("P.M17207", 5, 9, "total_error_le k m C γ N hk w815056 hmN w819175 hC w528902 w369475"),
        theorem("P.M72925", 5, 9, "normalized_height T Q J q y e hT w513829 hV r hr f hf", names),
        rules("P.M66795", (120, 148)),
        "example : w750403 := rule_bounds",
        "example : w759394 := leaves_up",
        "example : w278221 := target_structure",
        "example : w164589 := small_ok",
        "example : w495491 := source_ok",
        rules("P.M24522", (54, 58)),
        "example : w486619 = queries := rfl",
        theorem("P.M24522", 64, 69, "queries_ok h hl", names),
        "section Costs",
        rules("P.M24522", (141, 141)),
        theorem("P.M24522", 143, 146, "factor_cost L hH hε hw hr hf S", names),
        theorem("P.M24522", 186, 191, "ideal_rule L hH hl hε hw hr", names),
        "end Costs",
        "variable {D : LocalLengthModel} {R : LocalRanks D}",
        theorem("P.M24522", 286, 287, "raw_selection hH hl w632629 hF", names),
        "example {A : ArithmeticData} (h : RankSelection A R) :",
        "    SelectionFromSizes (CertifiedSizes A) D := selection_from_sizes h",
        "end OriginalFromWitness",
    ])


def rank_selection_comparisons(directory):
    """Check source operations, exception calculus and the final selection statement."""
    names = (
        ("w036615.v879376", "depthOf"), ("G.w036615.v153197", "slotOf"),
        ("w036615", "WittCoordIdx"), ("w536022", "Label"), ("w131897", "Ω"),
        ("{A : v746865} {d : v622112 A}", "{A : ArithmeticData}"),
        ("w403962.w361980 d", "SizeWitness A"), ("w361980 d", "SizeWitness A"),
        ("w992336", "exceptAtMost"), ("w473136", "primes"),
        ("w689164", "LatticeExpression"), ("w756867", "leafCount"),
        ("w403962.w816080.w062365", "Preconditions"), ("w541061.v724991", "RuleSize"),
        ("w541061.w588642.v364617", "RankAtom.Bounded"), ("v783589", "All"),
        ("w991226", "SimultaneousRanks G.ranks"),
    )

    def source(module, i, j):
        text = original(directory, module, (i, j))
        for old, new in names:
            text = text.replace(old, new)
        return text.rstrip()

    def header(module, i, j, proof):
        stmt = source(module, i, j).removesuffix(" by")
        if not stmt.endswith(" :="):
            raise ValueError(f"Unexpected theorem header {module}:{i}–{j}")
        return stmt + " " + proof

    return "\n".join([
        """
namespace OriginalRankSelection
open scoped NNReal Real
open RationalAbcReading RationalAbcReading.LocalEstimate RationalAbcReading.Preliminary
open RationalAbcReading.Preliminary.Selection RationalAbcReading.WeightedCount.Support
set_option smartUnfolding false

section
variable {ι Ω : Type} (dep : ι → ℕ)
""",
        source("P.M38138", 27, 28),
        "example {n : ℕ} (s t : WittCoordIdx dep → ℝ≥0) :",
        "    wt dep (n := n) s t = weights dep s t := rfl",
        source("P.M97351", 192, 195),
        "example {N : ℕ} (q : ℕ) (k : ι → ℕ) (z : ι → ℤ) (E : Label dep → Ω → ZMod N) :",
        "    w900112 q k z E = frame q k z E := by",
        "  funext ⟨β, b⟩; cases b <;> rfl",
        "end",
        source("P.M92248", 13, 15),
        "example : @w374670 = @cleared := rfl",
        header("P.M52671", 18, 18, "leaves_map f x"),
        header("P.M58324", 29, 30, "primeFactor_count h0 hu"),
        source("P.M89334", 7, 32),
        "example : w195719 := exception_mono",
        "example : w919123 := exception_and",
        "example : w783210 := exception_family",
        "example : w682024 := exception_exists",
        "example : w657392 := exception_none",
        "example : w165608 := exception_large",
        "example : w704377 := exception_divisor",
        "variable {A : ArithmeticData} {n : ℕ}",
        header("P.M99090", 129, 132, "exception_list S sz c r"),
        "variable {G : ResidueGeometry A} {T : RuleSystem} {s : LocalParameters} {m Q' : ℕ}",
        "  {𝒲 : List (LatticeExpression (RankAtom T))}",
        "  (hlocal : LocalComposition A) (supply : IntegerSupply G)",
        "include hlocal supply in",
        header("P.M39455", 131, 133, "rank_selection hlocal supply pre hT tol hw hsum"),
        "end OriginalRankSelection",
    ])


def integer_supply_comparisons(directory):
    """Replay rank, leaf and first-prime formulas under their explicit interfaces."""
    def section(module, i, j, names=()):
        text = original(directory, module, (i, j)).rstrip()
        for old, new in names:
            text = text.replace(old, new)
        return text

    def header(module, i, j, proof, names=()):
        text = section(module, i, j, names)
        if not text.endswith(" := by"):
            raise ValueError(f"Unexpected header {module}:{i}–{j}")
        return text.removesuffix(" by") + " " + proof

    rank = (
        ("Type*", "Type"), ("[w919496 L]", "{r : L → ℝ} (v : RankValuation r)"),
        ("w919496.v560712", "rankGap r"),
    )
    evaluation = (
        ("(h : K.w919035) (hs : w554842 K dep τ)", "(h : Preconditions S b C J t Q)"),
        ("A.M.Sub Unit", "D.carrier"), ("w539527 A n (w536022 dep)", "IntegerFrame.LocalValues G T"),
        ("w689164", "LatticeExpression"), ("v783589", "All"), ("a.w122264", "B.Approximates D"),
        ("w756867", "leafCount"), ("K.Q", "Q"),
    )
    prime = (
        ("K.w919035", "Preconditions S b C J t Q"), ("K.w141924", "Preconditions S b C J t Q"),
        ("w554842 K dep τ", "FrameBounds T Q"), ("w348423 K dep τ", "IntegerGrid T S J t Q"),
        ("w183528 K τ l", "gridHeight Q (T.τ l)"), ("τ l * K.J", "(T.τ l : ℝ) * J"),
        ("w319818 R q m ∧", "(PrimeStep S J t Q q m ∧ (∀ x : GridEdge T Q, "
                                  "(x.2 : ℕ) + 1 ≤ gridHeight Q (T.τ (slotOf x.1)) → R.step x q m)) ∧"),
        ("w319818 R q m", "PrimeStep S J t Q q m"), ("R.w489553 q ω", "R.direction ω q"),
        ("ι", "T.ι"), ("K.J", "J"), ("K.Q", "Q"),
    )
    return "\n".join([
        """
namespace OriginalIntegerSupply
open scoped NNReal Real
open RationalAbcReading RationalAbcReading.LocalEstimate RationalAbcReading.Preliminary
open RationalAbcReading.Preliminary.Selection RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Preliminary.ResidueSampling
set_option smartUnfolding false

section
variable {L : Type} [Lattice L] (val : L → ℝ)
""",
        section("P.M01175", 26, 26),
        "example (a b : L) : v560712 val a b = rankGap val a b := rfl",
        "end",
        header("P.M72146", 15, 16, "v.sup_gap a a' b b'", rank),
        header("P.M72146", 21, 22, "v.inf_gap a a' b b'", rank),
        """
variable {A : ArithmeticData} {T : RuleSystem} {S : SizeWitness A T.n}
  {b C Q m : ℕ} {J t : ℝ} {q : Nat.Primes} {G : ResidueGeometry A}
  {D : RankReduction G} {B : IntegerFrame (T := T) S J}
""",
        header("P.M72146", 110, 114, "IntegerFrame.Approximates.eval_exact h f U ϱ c x hx hw", evaluation),
        header("P.M72146", 129, 133, "IntegerFrame.Approximates.eval h f U ϱ c x hx hw", evaluation),
        section("P.M97351", 29, 29, (("w183528 (l : ι)", "w183528 (Q : ℕ) (τ : ℝ≥0)"),
                                    ("τ l", "τ"), ("K.Q", "Q"))),
        "example : w183528 = gridHeight := rfl",
        header("P.M42109", 95, 98, "hg.cap_bounds h (hs.weights l)", prime),
        header("P.M17789", 103, 107, """by
  obtain ⟨q, k, ⟨hm, edges, dirs⟩, hq⟩ := R.choose_prime h hs w867326 M w965095 hM w625586
  exact ⟨q, k, ⟨hm, edges⟩, hq, dirs⟩""", prime),
        "example {H : CutGeometry D} {h : fromArithmetic A = Coordinates.experiment}",
        "    (grid : GridSupply H h) : RankSelection A G.ranks := rank_selection_of_grid grid",
        "end OriginalIntegerSupply",
    ])


def residue_sampling_comparisons(directory):
    """Insert into check_abc.py alongside size_construction_comparisons."""
    def replay(module, rows):
        examples = []
        for start, end, proof in rows:
            source = original(directory, module, (start, end)).strip()
            if not source.startswith("theorem ") or not source.endswith((" := by", " :=")):
                raise ValueError(f"Expected theorem header at {module}:{start}–{end}")
            statement = source.split(" ", 2)[2].rsplit(" :=", 1)[0]
            examples.append(f"example {statement} := {proof}")
        return "\n".join(examples)

    sampling = original(directory, "P.M48730", (42, 43)).strip()
    if not sampling.startswith("theorem w651118 ") or not sampling.endswith(" := by"):
        raise ValueError("Expected project 11 sampling header")
    sampling = sampling.removeprefix("theorem w651118 ").removesuffix(" := by")
    sampling = sampling.replace("[NeZero q] : ∃", "[NeZero q], ∃")
    for old, new in [
        ("w131897", "A.Ω"), ("w369767", "A.uniform"),
        ("v780494", "A.probability"), ("w080701.v339805", "A.integerSample"),
    ]:
        if old not in sampling:
            raise ValueError(f"Missing sampling projection {old}")
        sampling = sampling.replace(old, new)

    return "\n".join([
        """
namespace OriginalResidueSampling
open MeasureTheory ProbabilityTheory
open RationalAbcReading.Preliminary RationalAbcReading.Preliminary.ResidueSampling
open scoped NNReal BigOperators ENNReal
""",
        original(directory, "P.M02194", (14, 15)),
        "example {α : Type} [MeasurableSpace α] (p q : Measure α) : w514042 p q = variation p q := rfl",
        "example : w631431 = boxLaw := rfl",
        original(directory, "P.M66599", (12, 14)),
        replay("P.M66599", [
            (16, 17, "Box.project_injective μ e"),
            (25, 27, "Box.split_independent_coordinate μ a e he"),
            (40, 41, "Box.combine_sum_coordinates μ ν"),
            (47, 49, "Box.combine_option_coordinates μ ν"),
            (63, 64, "Box.evaluate_unit ν"),
            (67, 68, "Box.constant_unit ν"),
        ]),
        "end Pi",
        original(directory, "P.M66599", (73, 73)),
        "example : box = Box.box := rfl",
        replay("P.M66599", [
            (75, 75, "Box.zero_mem_box z"), (78, 78, "Box.mem_box_iff"),
            (81, 81, "Box.boxLaw_eq_uniformOn z"), (84, 84, "Box.boxLaw_probability z"),
            (88, 89, "Box.boxLaw_singleton z x"), (95, 95, "Box.boxLaw_outside z"),
        ]),
        original(directory, "P.M74467", (12, 13)),
        replay("P.M74467", [
            (15, 16, "variation_le_of_one_sided h"), (23, 24, "uniformOn_real hA S"),
            (30, 32, "variation_uniformOn_le hA hB hA' hB' h₁ h₂"),
            (63, 64, "map_uniformOn_injective hA hf"),
            (71, 72, "uniformOn_real_singleton hA a"),
            (78, 79, "prod_uniformOn hA hB"),
            (87, 90, "variation_of_parameterized_map p p' q f w757149 hε h"),
        ]),
        "omit [DiscreteMeasurableSpace α] in",
        replay("P.M74467", [(114, 115, "project_injective μ e")]),
        "end w206673",
        original(directory, "P.M74467", (125, 125), (182, 182)),
        "example : w842384 = remainderLaw := rfl",
        "example : w061728 = quotientRemainderLaw := rfl",
        replay("P.M74467", [
            (127, 127, "remainderLaw_probability hu"),
            (162, 162, "variation_translate_boxLaw z m"),
            (184, 184, "quotientRemainderLaw_probability z hu"),
            (231, 232, "variation_divmod_le z hu"),
            (237, 238, "variation_reconstruct_le z hu"),
            (245, 246, "variation_quotient_le z hu"),
            (252, 253, "variation_remainder_le z hu"),
            (259, 259, "remainder_one p"),
            (267, 269, "variation_remainders_le_sum z Q hQ"),
        ]),
        "namespace w932335",
        original(directory, "P.M63189", (14, 16)),
        "end w932335",
        "variable {Γ : Type}",
        replay("P.M17797", [(103, 104, "probability_equiv e p")]),
        replay("P.M12605", [(36, 37, "match_by_permutation f f'")]),
        f"example (A : ArithmeticData) : Sampling A = (∀ {sampling}) := rfl",
        """
example {A : ArithmeticData} [MeasurableSpace A.Ω] {μ : Measure A.Ω}
    [IsProbabilityMeasure μ] (S : SamplingLaws A μ) : Sampling A :=
  sampling_of_laws S
example {A : ArithmeticData} [MeasurableSpace A.Ω] {μ : Measure A.Ω}
    [IsProbabilityMeasure μ] (S : SamplingLaws A μ) (hc : A.heightBound 2000)
    (supply : ArithmeticSupply A) (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (lift : LevelLiftEstimate A) (first : FirstFamilyLaws A) (exchange : ExchangeLaw A) :
    SizeConstruction (CertifiedSizes A) :=
  size_construction_of_sampling_laws S hc supply degree_nn lift first exchange
end OriginalResidueSampling
""",
    ])


def coordinate_experiment_comparisons(directory):
    """Use alongside residue_sampling_comparisons with RationalAbc.ExchangeUniformity imported."""
    def replay(module, *rows):
        examples = []
        for start, end, proof in rows:
            raw = original(directory, module, (start, end)).strip()
            if not raw.startswith("theorem ") or " :=" not in raw:
                raise ValueError(f"Expected theorem header at {module}:{start}–{end}")
            header = raw.split(" ", 2)[2].split(" :=", 1)[0]
            examples.append(f"example {header} := {proof}")
        return "\n".join(examples)

    return "\n".join([
        """
noncomputable section
namespace OriginalCoordinateExperiment
open MeasureTheory ProbabilityTheory
open RationalAbcReading.Preliminary RationalAbcReading.Preliminary.ResidueSampling
open RationalAbcReading.Preliminary.ResidueSampling.Coordinates
set_option warn.classDefReducibility false
""",
        original(directory, "P.M64137", (13, 15), (21, 35), (48, 49)),
        "namespace w932335",
        original(directory, "P.M63189", (14, 16)),
        "end w932335",
        original(directory, "P.M27058", (13, 13), (15, 21), (24, 25), (28, 29), (73, 74)),
        original(directory, "P.M17797", (15, 15)),
        original(directory, "P.M32900", (30, 34)),
        "namespace w080701",
        original(directory, "P.M84161", (17, 17), (30, 31)),
        "end w080701",
        original(directory, "P.M02194", (14, 15)),
        original(directory, "P.M74467", (125, 125)),
        """
example : v642603 = Coordinates.Index := rfl
example : w131897 = Outcome := rfl
example : w682678 = Coordinates.measure := rfl
example : v780494 = Coordinates.probability := rfl
example (f : w131897 → Γ) : Loc f = IsLocal f := rfl
example (I : Finset v642603) : w934409 I = Values I := rfl
example (I : Finset v642603) : w886509 I = read I := rfl
example (I : Finset v642603) : v973109 I = Coordinates.extend I := rfl
example [Fintype Γ] (f : w131897 → Γ) : w369767 f = Uniform f := rfl
example : v558972 = Coordinates.index := rfl
example : v724479 = residue := rfl
example (q : ℕ) [NeZero q] : w532904 q = finResidue q := rfl
example : w080701.v339805 = centered := rfl
example (I : Finset v642603) (B : w934409 I → Prop) :
    v780494 (fun ω => B (w886509 I ω)) = w932335.v780494 B :=
  probability_read I B
""",
        replay("P.M17797",
               (17, 17, "read_extend I x"), (20, 21, "extend_read h ω"),
               (27, 27, "read_local I"), (50, 50, "IsLocal.comp h f"),
               (55, 56, "IsLocal.tuple h"), (89, 90, "common_support h h'"),
               (94, 94, "measurable_read I"), (97, 98, "read_singleton I x")),
        replay("P.M60024", (14, 14, "IsLocal.measurable h")),
        replay("P.M74183", (13, 13, "read_uniform I")),
        # These two statements use the archived probability and locality definitions directly.
        replay("P.M17797", (187, 187, "Coordinates.laws.uniform_event (E := E) h P")),
        "section",
        original(directory, "P.M54853", (13, 13), (16, 16)),
        replay("P.M54853", (30, 30, "Coordinates.laws.uniform_pair (E := E) hE w713276")),
        "end",
        "variable [Fintype Γ] [Fintype Δ] in",
        replay("P.M13429", (88, 88, "Uniform.equiv h e")),
        replay("P.M70893", (28, 28, "card_singleton hq l"), (33, 34, "fresh_support I hq")),
        """
-- P.M70893:15 identifies the kernel in the final conjunct of lines 42–43.
example (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset v642603) :
    ∃ (E : w131897 → Γ) (J : Finset v642603), Disjoint I J ∧ w369767 E ∧ Setoid.ker E = w253013 J := by
  obtain ⟨E, J, hd, hu, hker⟩ := fresh_draw Γ I
  exact ⟨E, J, hd, hu, Setoid.ext hker⟩
variable {q : ℕ} in
""",
        replay("P.M11481", (21, 21, "residue_uniform h l")),
        "variable {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] in",
        replay("P.M60024", (121, 122, "variation_le_disagreement hf hg")),
        replay("P.M19073", (32, 33, "map_after_local l f"), (36, 38, "variation_after_local l f p"),
               (42, 43, "variation_unit l p")),
        original(directory, "P.M43777", (14, 15)),
        replay("P.M43777", (17, 17, "probability_mono h"), (19, 19, "probability_nonneg A"),
               (21, 24, "variation_remainders_via l Q hQ p")),
        original(directory, "P.M43777", (28, 28)),
        replay("P.M43777", (30, 31, "representatives_law h"),
               (56, 58, "variation_le_mismatch (E := E) l h"), (67, 69, "couple_tuple (q := q) l")),
        "end Index",
        replay("P.M48730", (19, 19, "centered_local z 0"), (21, 21, "centered_variation hz"),
               (42, 43, "sample z q"), (42, 43, "sample_via_tuple z q")),
        """
example (A : ArithmeticData) : Sampling A = (fromArithmetic A).sampling := rfl
example (A : ArithmeticData) (h : fromArithmetic A = experiment) : Sampling A :=
  Coordinates.sampling h
example {A : ArithmeticData} (h : fromArithmetic A = experiment)
    (hc : A.heightBound 2000) (supply : ArithmeticSupply A)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (lift : LevelLiftEstimate A) (first : FirstFamilyLaws A) (exchange : ExchangeLaw A) :
    SizeConstruction (CertifiedSizes A) :=
  size_construction_of_coordinates h hc supply degree_nn lift first exchange
end OriginalCoordinateExperiment
end
""",
    ])


def potential_comparisons(directory):
    """Replay the unscaled estimates and the normalized model conclusion."""
    def section(module, i, j, names=()):
        text = original(directory, module, (i, j)).rstrip()
        for old, new in names:
            text = text.replace(old, new)
        return text

    def header(module, i, j, proof, names=()):
        text = section(module, i, j, names)
        if not text.endswith(" := by"):
            raise ValueError(f"Unexpected header {module}:{i}–{j}")
        return text.removesuffix(" by") + " " + proof

    common = (
        ("{A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}", ""),
        ("K.w919035", "Preconditions S b C J t Q"), ("K.w141924", "Preconditions S b C J t Q"),
        ("K.Q", "Q"), ("K.J", "J"), ("K.w338779", "√S.κ'"), ("K.w014017", "(S.lam : ℝ)"),
        ("K.w717789 2", "(S.lam : ℝ) / (Q : ℝ) ^ 2"),
        ("K.w717789 7", "(S.lam : ℝ) / (Q : ℝ) ^ 7"),
        ("w439130.v023688", "integerLogHeight"),
    )
    cuts = common + (
        ("w554842 K dep τ", "B.HasSamples"), ("A.M.Sub Unit", "D.carrier"),
        ("w539527 A n (w536022 dep)", "LocalValues G T₀"),
        ("a.w122264", "B.Approximates D"), ("w919496.v560712", "rankGap D.rank"),
    )
    model = common + (
        ("{A : v746865} {d : v622112 A} (T : w439130.w673368)", ""),
        ("{K : w444176 d T.n} {a : v235887 K T.dep T.τ} (V : a.v295377)",
         "{f : IntegerAtom T₀ → D.carrier} {directions : List (T₀.ι → ℝ≥0)} "
         "(V : IntegerPotential B D Q f directions) (value_eq : ∀ x, B.value x = D.rank (x.eval f))"),
        ("w560388.w816080", "LocalParameters"), ("w300987.w038599", "RuleSize"),
        ("w077423", "AdmissibleData"), ("w300987.w175935", "RankModel"),
        ("w689164", "LatticeExpression"), ("w300987.w226221", "RankAtom"),
        ("w919496.val (x.eval L.value)", "L.rank (x.eval L.val)"),
        ("w919496.val", "D.rank"), ("G.v995607.map", "RankConstraint.map"),
        ("w300987.w127686", "Tagged"), ("w374670", "cleared"),
        ("a.q", "B.q"), ("a.w734448", "B.cap"), ("V.w130487", "f"),
        ("a.w655499 r.ω", "r.ω ∈ directions"),
        ("T.", "T₀."), (" T ", " T₀ "), (" T)", " T₀)"),
    )
    return "\n".join([
        """
namespace OriginalPotential
open scoped NNReal Real
open RationalAbcReading RationalAbcReading.LocalEstimate RationalAbcReading.Preliminary
open RationalAbcReading.Preliminary.Selection RationalAbcReading.Preliminary.Selection.IntegerFrame
open RationalAbcReading.WeightedCount.Support
set_option smartUnfolding false
variable {A : ArithmeticData} {T₀ : RuleSystem} {S : SizeWitness A T₀.n}
  {b C Q : ℕ} {J t : ℝ} {G : ResidueGeometry A}
  {D : RankReduction G} {B : IntegerFrame (T := T₀) S J}
""",
        header("P.M72146", 139, 142, "hT.same_local h hs hT' hc", cuts),
        header("P.M11911", 29, 32, "potential_shift_bound (Q := Q) (by exact_mod_cast h.large) hδ hr0 hr", common),
        "private theorem w936512 " + header("P.M11911", 47, 49, "hT.same_cut h hs hT'",
                                            cuts + (("{a : v235887 K dep τ} ", ""),)),
        header("P.M98938", 13, 13, "height_eq_log x", common),
        section("P.M98938", 21, 22) + " := sum_by_index F",
        header("P.M98938", 29, 32, "potential_budget h hQ", common),
        header("P.M98938", 57, 61, "normalize_balance lm ln g hσ w513829 w911673 hL hE"),
        header("P.M98938", 71, 81, """by
  have hJ : 0 < J := by linarith [h.scale.J_large]
  have hp : 0 < Q := lt_of_lt_of_le (by norm_num) h.large
  obtain ⟨-, hadm, hz, hsmall⟩ := clear_bounds T₀ B.q B.cap y e hJ hp hQ' B.lower w573381
  obtain ⟨L, hL⟩ := V.encodes h value_eq hyp hQ hQ' y e w573381
    (fun r hr => ⟨w040236 r hr, fun l => (w573381.wt r hr l).imp_right And.left⟩) hadm hz hsmall
  exact ⟨L, fun x => (hL x).trans (value_eq _)⟩""", model),
        "end OriginalPotential",
    ])


def level_comparisons(directory):
    """After coordinate_experiment_comparisons with RationalAbc.LevelAssembly imported."""
    def header(module, start, end):
        raw = original(directory, module, (start, end)).strip()
        if not raw.startswith("theorem ") or " :=" not in raw:
            raise ValueError(f"Expected theorem header at {module}:{start}–{end}")
        return "example " + raw.split(" ", 2)[2].split(" :=", 1)[0] + " := "

    def project(raw, rules):
        for old, new in rules:
            if old not in raw:
                raise ValueError(f"Missing filtration operation {old}")
            raw = raw.replace(old, new)
        return raw

    addition = "\n".join([
        "section Binary",
        "variable {y z : A.Global}",
        header("P.M61577", 16, 17) + "round_level G w971534 hy t",
        header("P.M61577", 29, 31) + "binary_height G hA hr w971534 w001209 hy hz T",
        "end Binary",
        original(directory, "P.M61577", (44, 54)),
        header("P.M61577", 56, 58) + """by
  obtain ⟨Y, err, steps, h⟩ := add_levels G y hA hρ fin w501155 s hs
  exact ⟨Y, err, steps, h.regular, h.mean, h.nonneg, h.height, h.red⟩""",
    ])
    common = [
        ("A.M.F", "A.Global"),
        ("d.D", "A.degree"), ("dist (A.w420401", "A.distance P (A.reduce"),
    ]
    addition = project(addition, common + [
        ("A.w152852", "A.regular"), ("w904492.w327685", "A.stepBound"),
        ("y.v804745", "G.bounded y"), ("dist y' (t • y)", "G.dist y' (G.scale t y)"),
        ("d.w339979", "A.heightBound"), ("y ⊞₂ z", "G.combine y z"), ("A.v345744", "G.defect"),
        ("Y.v463997", "G.mean Y"), ("(y l).v463997", "G.mean (y l)"),
        ("(A.res P).M.F", "A.Fibre P"), ("f 0 = 0", "f 0 = A.reduce P G.origin"),
        ("f u ⊞₂ f v", "G.localAdd P (f u) (f v)"), ("w499469 d", "w499469 G"),
    ])
    assembled = project(original(directory, "P.M27798", (47, 58)), common + [
        ("w745122 (p := P) (A.res P) n", "ResidueFamily A.Ω (A.Fibre P) P n"),
        ("w131897", "A.Ω"), ("y.v463997", "G.mean y"),
        ("w369767", "A.uniform"), ("v780494", "A.probability"),
    ])
    target = project(original(directory, "P.M36416", (28, 30)), [
        ("def w400157 : Prop := ∀ {A : v746865} {d : v622112 A}", "def w400157 : Prop := ∀"),
        ("w178017 d n", "SizeWindow A n"), ("A.M.F", "A.Global"), ("A.w152852", "A.regular"),
        ("w904492.w327685", "A.stepBound"), ("w381683 d", "w381683 G"),
        ("w927159", "quadraticMass"), ("w080701.v339805", "A.integerSample"),
    ])
    return "\n".join([
        """
namespace OriginalCoordinateExperiment
open RationalAbcReading.Preliminary.ResidueSampling
open RationalAbcReading.Preliminary.ResidueSampling.Coordinates
variable {N : Type} [w855532 N] [DecidableEq N] in
""",
        original(directory, "P.M64137", (39, 39)),
        "namespace w080701",
        original(directory, "P.M84161", (26, 29)),
        """
theorem kernel_iff {L : w131897 → ℤ} {I : Finset v642603} :
    v973332.w662836 (Setoid.ker L) I ↔ DependsOn L (I : Set v642603) := by
  constructor
  · intro h ω ω' e
    apply h
    exact funext fun i => e i i.2
  · intro h ω ω' e
    change (fun i : I => ω i) = fun i : I => ω' i at e
    exact h fun i hi => congrFun e ⟨i, hi⟩

theorem finite_test_iff {J z : ℝ} {L : w131897 → ℤ} :
    v322820 J z L ↔ FiniteBoxTest J z L := by
  unfold v322820
  simp only [kernel_iff]
  rfl
""",
        header("P.M17797", 116, 116) + "probability_eq_countOn h",
        header("P.M84161", 193, 193) + "finite_test_iff.2 (centered_box_test w513829 hz l)",
        "set_option linter.unusedVariables false in",
        header("P.M84161", 196, 196) + "centered_bound z l ω",
        header("P.M84161", 202, 202) + "centered_depends z l",
        """
end w080701
end OriginalCoordinateExperiment

namespace OriginalLevelAssembly
open scoped NNReal BigOperators
open RationalAbcReading.Preliminary RationalAbcReading.Preliminary.ResidueSampling
open RationalAbcReading.Preliminary.Levels
namespace w080701
""",
        original(directory, "P.M68397", (15, 17)),
        "end w080701",
        "variable {A : ArithmeticData} (G : Geometry A) {n : ℕ} {Λ : Finset ℝ}",
        "open Classical in",
        header("P.M48730", 118, 120) + "weights_eq_sum (Λ := Λ) η j",
        header("P.M48730", 125, 126) + "step_budget ht b hN",
        "section Addition",
        addition,
        """
example {c : ℝ} {ρ : ℕ} {s : Finset ι} {Y : A.Global} {err : Nat.Primes → ℝ} :
    w499469 G y c ρ s Y err ↔ SumBound G y c ρ s Y err :=
  ⟨fun h => ⟨h.fin, h.mean, h.w354834, h.height, h.red⟩,
   fun h => ⟨h.regular, h.mean, h.nonneg, h.height, h.red⟩⟩
end Addition
""",
        original(directory, "P.M48730", (57, 57)),
        assembled,
        """
example {c : ℝ} {b C : ℕ} {J t κ : ℝ} {ζ : ∀ P : Nat.Primes, ResidueFamily A.Ω (A.Fibre P) P n}
    {j : Fin n} {z : ℝ} {L : A.Ω → ℤ} {y : A.Global} {B : Finset ℕ} {err : Nat.Primes → ℝ} :
    w381683 G c b C J t κ ζ j z L y B err ↔
      |G.mean y| ≤ 4 * t ^ 2 ∧ LiftEstimate A c b C J t κ ζ j z L y B err :=
  ⟨fun h => ⟨h.mean, h.w354834, h.height, h.w057403, h.red⟩,
   fun h => ⟨h.1, h.2.err_nonneg, h.2.height, h.2.exceptional_card, h.2.red⟩⟩
""",
        target,
        """
example (h : fromArithmetic A = Coordinates.experiment) (supply : SingleSupply G) : w400157 G := by
  intro n W j z hz hz'
  obtain ⟨y, bad, err, step, mean, lift⟩ := canonical_assemble G h supply W j z hz hz'
  exact ⟨y, bad, err, step, mean, lift.err_nonneg, lift.height, lift.exceptional_card, lift.red⟩

example (h : fromArithmetic A = Coordinates.experiment) (supply : SingleSupply G) :
    LevelLiftEstimate A := level_lift_estimate G h supply
end OriginalLevelAssembly
""",
    ])


def single_exchange_comparisons(directory):
    """Compare the new definitions and the statement of w280393 with source text rewritten to the shared operations."""
    def project(raw, rules):
        for old, new in rules:
            if old not in raw:
                raise ValueError(f"Missing single exchange text {old}")
            raw = raw.replace(old, new)
        return raw

    def example(module, start, end, head, proof, rules):
        raw = original(directory, module, (start, end)).strip()
        if not raw.startswith(head + " ") or not raw.endswith((":=", ":= by")):
            raise ValueError(f"Unexpected header at {module}:{start}–{end}")
        return project(raw, rules).removesuffix(":= by").removesuffix(":=") + ":=\n  " + proof

    double = project(original(directory, "P.M54853", (69, 70)), [
        ("w131897", "Ω"), ("v532100 E α γ s", "shear p n E α γ s"),
        ("w023032 E α γ t", "shifted_value p n E α γ t"),
    ])
    combination = project(original(directory, "P.M89833", (64, 70)), [
        ("def w090445.w389865 {n η Λ} (𝒥 : w090445 W n η Λ)", "def w389865 (𝒥 : LevelSystem G n η Λ)"),
        ("w131897 → ZMod (p ^ n)", "A.Ω → ZMod ((Q : ℕ) ^ n)"),
        ("OnePoint (ZMod p)", "OnePoint (ZMod (Q : ℕ))"), ("W.M.F", "A.Fibre Q"),
        ("(s : ZMod p) =>", "(s : ZMod (Q : ℕ)) =>"),
    ])
    # The first comparison specializes to residues. Below we also retain the full
    # projective quantifiers and apply the restriction proof from P.M78494:115–125.
    identity = project(original(directory, "P.M89833", (71, 79)), [
        ("def w090445.w576916 {n η Λ} (𝒥 : w090445 W n η Λ) : Prop :=",
         "def w576916 (I : Interpolation G) (𝒥 : LevelSystem G n η Λ) : Prop :="),
        ("w131897 → ZMod (p ^ n)", "A.Ω → ZMod ((Q : ℕ) ^ n)"),
        ("(N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))", "(N : Finset (ZMod (Q : ℕ))) (s : ZMod (Q : ℕ))"),
        ("w369767", "A.uniform"), ("w926984 p (N.map (v343061 p))", "I.interpolate N"),
        ("(fun v => (lo η l).toNNReal • 𝒥.w389865 l j E₁ E₂ (Function.invFun (v343061 p) v)) (v343061 p s)",
         "(fun v => G.scale (lo η l).toNNReal (w389865 𝒥 l j E₁ E₂ v)) s"),
        ("w225675 h", "G.norm h"),
        ("dist h (((N.card : ℝ≥0) * (lo η l).toNNReal) • 𝒥.w389865 l j E₁ E₂ s)",
         "A.distance Q h (G.scale ((N.card : ℝ≥0) * (lo η l).toNNReal) (w389865 𝒥 l j E₁ E₂ s))"),
        ("v489123", "logRatio"), ("v579514", "levelHi"), ("lo η", "levelLo η"),
    ])
    projective_identity = project(original(directory, "P.M89833", (71, 79)), [
        ("def w090445.w576916 {n η Λ} (𝒥 : w090445 W n η Λ) : Prop :=",
         "def projectivePair (𝒥 : LevelSystem G n η Λ) : Prop :="),
        ("w131897 → ZMod (p ^ n)", "A.Ω → ZMod ((Q : ℕ) ^ n)"),
        ("ZMod p", "ZMod (Q : ℕ)"), ("w369767", "A.uniform"),
        ("w926984 p", "J.interpolate"), ("v343061 p", "projectiveEmbedding Q"),
        ("(lo η l).toNNReal • 𝒥.w389865 l j E₁ E₂ (Function.invFun (projectiveEmbedding Q) v)",
         "G.scale (lo η l).toNNReal (w389865 𝒥 l j E₁ E₂ (Function.invFun (projectiveEmbedding Q) v))"),
        ("w225675 h", "G.norm h"),
        ("dist h (((N.card : ℝ≥0) * (lo η l).toNNReal) • 𝒥.w389865 l j E₁ E₂ s)",
         "A.distance Q h (G.scale ((N.card : ℝ≥0) * (lo η l).toNNReal) (w389865 𝒥 l j E₁ E₂ s))"),
        ("v489123", "logRatio"), ("v579514", "levelHi"), ("lo η", "levelLo η"),
    ])
    segment = project(original(directory, "P.M26719", (16, 16)), [
        ("w583508 W n", "LevelOperator Ω X p n"),
    ])
    line_pair = project(original(directory, "P.M16159", (20, 21)), [
        ("w583508 W n", "LevelOperator Ω X p n"), ("w131897", "Ω"), ("W.M.F", "X"),
    ])
    prime_field = project(original(directory, "P.M13756", (23, 25)), [
        (" {M : w322504.{0} (w702044 p)}", ""), ("M.F", "A.Fibre Q"), ("ZMod p", "ZMod (Q : ℕ)"),
        ("w926984 p", "J.interpolate"), ("v343061 p", "projectiveEmbedding Q"),
    ])
    # Keep the first two conclusions of w387517 with the full parameter range.
    # The third conjunct of the archive is a separate error estimate.
    segments = project(original(directory, "P.M26719", (68, 74)).strip(), [
        ("w387517 :", "def w387517 (η l : ℝ) (T : ℕ → LevelOperator A.Ω (A.Fibre Q) Q n) : Prop :="),
        ("ZMod p", "ZMod (Q : ℕ)"),
        ("E₁ E₂ s,", "(E₁ E₂ : A.Ω → ZMod ((Q : ℕ) ^ n)) (s : OnePoint (ZMod (Q : ℕ))),"),
        ("w369767 (v908891 E₁ E₂)", "A.uniform (fun ω => (E₁ ω, E₂ ω))"),
        ("(G ", "(T "), ("v489123", "logRatio"), ("lo η", "levelLo η"), ("v579514", "levelHi"),
        ("w225675", "coneNorm"), ("v812354 p", "v812354 J"),
    ]).removesuffix(" ∧")
    # Check the off-node conclusion independently of the completed record.
    # The evaluation of a section is the interpolant at s (P.M81457:28).
    off_nodes = example("P.M81457", 64, 65, "theorem w054824",
        "ProjectiveInterpolation.off_nodes_of_density probe left right evaluate evalNorm evalInner "
        "sectionOf stage limit realize dense finite_test N z h2 s hs ξ hξ h0 η", [
        ("theorem w054824", "example"), ("w250134 p M", "Y"), ("w530770", "coneInner"),
        ("v090231 p N z", "sectionOf N z"), ("w628217.v748064", "probe"),
        ("w926984 p N z s", "evaluate s (sectionOf N z)"),
    ])
    # The scalar formulas below retain the archived parameter bounds.
    # The reading proofs need only positivity and containment of the window.
    moments = example("P.M68397", 62, 64, "theorem w478944.w172837",
        "window_moments h.w512593 h.w173977 (show 0 < l by linarith [h.w079641]) "
        "(window_subset h.w173977 h.w079641 h.lp)", [
        ("theorem w478944.w172837", "example"),
    ])
    split = example("P.M47456", 18, 21, "private theorem w308274",
        "split_window h.w512593 h.w173977 (show 0 < l by linarith [h.w079641]) hα hk e μ", [
        ("private theorem w308274", "example {η l : ℝ}"),
    ])
    # Fix independent directions and their Gram laws. Specialize the
    # measure to the log measure of P.M13756:22 as in the level calculation.
    ray_distance = example("P.M08575", 106, 107, "theorem w893645", "D.dist_sq ha ha'", [
        ("theorem w893645", "example"), ("w485894", "ValidProfile"), (" (hd : d ≠ 0)", ""),
        ("B.F a d", "D.point a"), ("B.F a' d", "D.point a'"), ("B.m", "logMeasure p"),
    ])
    product_distance = example("P.M08575", 117, 119, "theorem w484499",
        "by\n    rw [D.dist_sq ha ha', E.dist_sq hb hb']\n    exact (D.plane E orth).distance ha hb ha' hb'", [
        ("theorem w484499 (hd : LinearIndependent (ZMod p) ![d, d'])", "example"),
        ("w485894", "ValidProfile"), ("B.F a d", "D.point a"), ("B.F a' d", "D.point a'"),
        ("B.F b d'", "E.point b"), ("B.F b' d'", "E.point b'"),
    ])
    # Opposites mean box sum zero (P.M44585:38). On such a pair the
    # filtration test is equivalent to cancellation (P.M17602:45–46).
    # We check the two conclusions under the abstract interpolation laws.
    def shift_example(start, end, name, proof):
        return example("P.M23016", start, end, "theorem " + name, proof, [
            ("theorem " + name, "example"), ("w559729 M", "Z"),
            ("w560912.w880964 n n'", "n ⊞₂ n' = 0"), ("w560912.w746031", "IsConeOrthogonal"),
            ("w926984 p", "J.interpolate"),
        ])

    # The two base directions and membership predicate have the same
    # fields on a general metric cone. Compare the actual statements of
    # the operations used to remove the common term from a distance.
    base_predicates = project(original(directory, "P.M08575", (43, 47)), [
        ("M.F", "Z"), ("w903466.w478944", "IsConeOrthogonal"),
    ])
    base_examples = []
    for start, end, name, proof in (
        (52, 52, "w365343", "T.box hx hy"),
        (59, 59, "shift", "T.shift hx c"),
        (61, 62, "v084743", "T.box_assoc hx hy c"),
        (65, 66, "w933315", "T.dist_shift hx hy c"),
        (70, 71, "w703333", "T.combine hx hy c"),
        (76, 76, "w554839", "T.pair_base hx"),
    ):
        head = "theorem " + name
        raw = example("P.M08575", start, end, head, proof, [(head, "example")])
        base_examples.append(raw.replace("w903466.w478944", "IsConeOrthogonal").replace("w530770", "coneInner"))
    shift_base = example("P.M08575", 78, 80, "theorem w708455", "T.interpolate_shift J C z s hz c", [
        ("theorem w708455", "example"), ("ZMod p", "K"), ("M.F", "Z"), ("v812354 p", "J.interpolate"),
    ])
    # Keep the scalar response explicit. Only the constant-weight gain
    # and the direction map enter these definitions. Use any finite set
    # of directions and the number k of interpolation nodes.
    response = project(original(directory, "P.M82173", (62, 64)), [
        ("N.card", "k"), ("w964486 N", "R.gain"), ("v054334 N", "R.direction"),
    ])
    response_split = example("P.M82173", 105, 107, "theorem w939682", "R.split_at s hμ h", [
        ("theorem w939682", "example"), ("N.card", "k"), ("v929462 N", "R.common"),
        ("w938749 N", "R.extra"),
    ])
    # Write V in the two chosen directions (P.M47207:93) and keep
    # the exact fold order of the archived finite sum.
    field = project(original(directory, "P.M06631", (116, 117)), [
        ("OnePoint (ZMod p)", "S"), ("M.F", "Z"),
        ("V B a", "((D s).point a ⊞₂ (D t).point a)"), ("v957874 B (b t) t", "(D t).point (b t)"),
    ])
    # P.M68397:159–175 combines the field representation with the
    # scalar split. Compare this implication, supplying the geometric
    # representation and orthogonality of the fixed pair of directions.
    field_split = example("P.M68397", 159, 163, "theorem w224904",
        "R.split_of_field D s t hγ orth field_eq h", [
        ("theorem w224904 (N : Finset (OnePoint (ZMod p)))", "example"),
        ("N.card", "k"), (" {s t} (hst : s ≠ t)", ""),
        ("v812354 p N (fun v => B.F γ (w990774 p d d' v)) s", "z"),
        ("B.F (fun μ", "(D s).point (fun μ"), ("B.F ({μ", "(D t).point ({μ"),
        (" (w990774 p d d' s)", ""), (" (w990774 p d d' t)", ""),
    ])
    # DualSlice keeps just the points and hyperplanes at one profile.
    dual = [("w803705 B γ", "A.midpoint"), ("w560912.w880964", "(fun x y : Z => x ⊞₂ y = 0)")]
    center_eq = example("P.M47207", 81, 82, "theorem w354287",
        "⟨A.midpoint_shift hγ ort s, A.midpoint_shift_inverse hγ s⟩", [
        ("theorem w354287", "example"), dual[0], ("V' B γ", "A.inverse"), ("V B γ", "A.axis"),
        ("v957874 B γ s", "(D s).point γ"), ("hyp B γ s", "A.hyperplane s"),
    ])
    center_opp = example("P.M47207", 78, 78, "theorem w297946",
        "A.midpoint_opposite hγ ort h", [("theorem w297946", "example"), *dual])
    slide = example("P.M47207", 175, 176, "theorem w064070", "IndicatorFrame.slide hn hy hy' c", [
        ("theorem w064070", "example"), ("M.F", "Z"), ("w560912.w880964 n n'", "n ⊞₂ n' = 0"),
        ("w478944", "IsConeOrthogonal"),
    ])
    # Keep the active condition and both profiles. Here the projective
    # family, its frames and the centered interpolation law replace B.
    centered_split = example("P.M68397", 159, 163, "theorem w224904",
        "J.split_of_centered e N D s t hst orth frames center hγ h", [
        ("theorem w224904 (N : Finset (OnePoint (ZMod p)))", "example"),
        ("{s t}", "{s t} (center : J.CenteredInterpolation e N s)"),
        ("v812354 p N (fun v => B.F γ (w990774 p d d' v)) s",
         "J.interpolate (N.map e) (fun v => (D (invFun e v)).point γ) (e s)"),
        ("B.F (fun μ", "(D s).point (fun μ"), ("B.F ({μ", "(D t).point ({μ"),
        (" (w990774 p d d' s)", ""), (" (w990774 p d d' t)", ""),
    ])
    threshold_split = project(centered_split, [
        ("(center : J.CenteredInterpolation e N s)", "(critical : ∀ I : Set ℝ, MeasurableSet I → "
         "∃ F : IndicatorFrame D (I.indicator Real.toNNReal), J.ThreeNodeFixed e F.centered ∧ (3 ≤ N.card → J.ZeroAtThreshold e N s F))"),
        ("J.split_of_centered e N D s t hst orth frames center", "J.split_of_threshold e N D s t hst orth four pair critical"),
    ])
    sharp = example("P.M12300", 51, 51, "theorem w228926", "J.sharp_dist four M z z' u", [
        ("theorem w228926", "example (M : Finset (OnePoint K)) (z z' : OnePoint K → Z) (u : OnePoint K)"),
        ("w926984 p N", "J.interpolate M"), (" s)", " u)"), ("v ∈ N", "v ∈ M"),
    ])
    # Read the variable-weight conclusion before restricting to a
    # constant weight. The geometric approximation is a separate input.
    half_mesh = example("P.M93192", 70, 71, "theorem w065423",
        "ProjectiveInterpolation.half_mesh_error hQ h", [
        ("theorem w065423", "example"), ("w694147", "CompleteValuedLattice"),
        ("w560912", "LatticeFiltration"), ("v296260", "totalValue"),
    ])
    # Only the size of the reference triple is needed for these formulas.
    fixed_rules = [("(S : w366606 M)", "(law : J.TransferLaw e S B) (zero : (0 : Z) ∈ B) (card : T.card = 3)"),
                   ("w926984 p", "J.interpolate"), ("v259673 p", "T"),
                   ("v343061 p", "e"), ("S.w132972", "S")]
    fixed_three = example("P.M93192", 93, 94, "theorem w513787",
        "law.three_fixed zero card s", [("theorem w513787", "example"), *fixed_rules])
    fixed_scaled = example("P.M93192", 101, 103, "theorem w756036",
        "(law.rescale j).three_fixed zero card s", [("theorem w756036", "example"), *fixed_rules])
    # Work in the native interval [O, ⊤]. Use I O for the quotient operator and J
    # upstairs. In the archive the interval carries the isomorphic module model.
    first_moment = example("P.M12300", 62, 62, "theorem w931324", "J.interpolate_firstMoment N z s", [
        ("theorem w931324", "example"), ("w926984 p", "J.interpolate"), ("v463997", "firstMoment"),
    ])
    indicator_pair = example("P.M83911", 17, 18, "theorem w610285", "J.indicator_of_pairing N z s h a", [
        ("theorem w610285", "example"), ("w559729 M", "LatticeFiltration A"), ("w530770", "coneInner"),
        ("w926984 p", "J.interpolate"), ("w560912.v777704", "indicatorFiltration"),
    ])
    bounded_output = example("P.M34577", 67, 67, "theorem w659963", "J.interpolate_bounded N z s mono hz", [
        ("theorem w659963", "example"), ("v804745", "BoundedLevels"), ("w926984 p", "J.interpolate"),
    ])
    truncate_sum = example("P.M34577", 99, 99, "theorem w866923",
        "ProjectiveInterpolation.exists_truncate_sum N z hε", [
        ("theorem w866923", "example"), ("v311397", "truncate"),
    ])
    quotient_rules = [
        ("v885827 M", "A"), ("w926984 p N (fun v =>", "(I O).interpolate N (fun v =>"),
        ("w926984 p", "J.interpolate"), ("w346158 ⊤ O le_top", "restrictInterval O ⊤"),
        ("w322504.w553964", "ValuedLattice.val"),
    ]
    quotient_sq = example("P.M34577", 77, 79, "theorem w171602",
        "J.quotient_interpolate_sq N z s I mono mono' lax hR hz O", [
        ("theorem w171602", "example"), ("v804745", "BoundedLevels"), ("w225675", "coneNorm"), *quotient_rules,
    ])
    quotient_small = example("P.M83911", 27, 28, "theorem w737360",
        "J.quotient_interpolate N z s I mono mono' lax four four' hε", [
        ("theorem w737360", "example"), *quotient_rules,
    ])
    top_quotient = [("M.F", "LatticeFiltration A"), ("w346158 A B h", "restrictInterval O ⊤")]
    quotient_contract = example("P.M66984", 98, 99, "theorem w628005",
        "ProjectiveInterpolation.quotient_contract O x y", [
        ("theorem w628005 (A B : M.Sub Unit) (h : B ≤ A)", "example (O : A)"), *top_quotient,
    ])
    quotient_smul = example("P.M66984", 140, 140, "theorem w627705",
        "ProjectiveInterpolation.quotient_smul O c x", [
        ("theorem w627705 (A B : M.Sub Unit) (h : B ≤ A)", "example (O : A)"), *top_quotient,
    ])
    quotient_box = example("P.M66984", 146, 147, "theorem w501572",
        "ProjectiveInterpolation.quotient_box x y hε", [
        ("theorem w501572", "example"), ("M.F", "LatticeFiltration A"), ("M.Sub Unit", "A"),
        ("w322504.w553964", "ValuedLattice.val"), ("w346158 ⊤ O le_top", "restrictInterval O ⊤"),
    ])
    # The construction of suitable bounded families remains an explicit input.
    quotient_fibre = example("P.M34042", 33, 37, "theorem w366606.w133974",
        "(J.transfer_of_quotients I mono mono' lax four four' e L B small).fibre C y hy ω w hw s", [
        ("theorem w366606.w133974 (S : w366606 M)", "example"), ("w559729 M", "LatticeFiltration A"),
        ("∀ a, S.v240138 ((y (v343061 p v)).step a)", "y (e v) ∈ B"), ("v343061 p", "e"),
        ("w926984 p", "J.interpolate"), ("S.w132972", "L"), ("w322081", "limitingGain"),
        ("w827764", "limitingMap"),
    ])
    transfer_rescale = example("P.M65763", 72, 74, "theorem w356510",
        "ProjectiveInterpolation.response_mul_prime_pow C ω j", [
        ("theorem w356510", "example"), ("w322081", "limitingGain"),
        ("w827764", "limitingMap"),
    ])
    transfer_approx = project(original(directory, "P.M65763", (40, 41)), [
        ("ε where", "ε := h.approx four w305471"), ("Y", "B"),
        ("theorem w648293.approx", "example (four : J.FourPointProbe)"),
        ("w559729 M", "Z"), ("w648293 p", "J.TransferLaw e"),
        ("v090508 p", "J.TransferError e"), ("v343061 p", "e"),
    ])
    transfer_full = example("P.M35418", 46, 50, "theorem w332306",
        "h.fibre C y hy ω w hw s", [
        ("theorem w332306 (hM : M.v296260 = 1)", "example {B : Set Z}"),
        ("w559729 M", "Z"), ("(hL : w182691 p L)", "(h : J.TransferLaw e L B)"),
        ("w105516 L (y (v343061 p v))", "y (e v) ∈ B"),
        ("w926984 p", "J.interpolate"), ("v343061 p", "e"),
        ("w322081", "limitingGain"), ("w827764", "limitingMap"),
    ])
    four_point = project(original(directory, "P.M77331", (33, 33)).strip(), [
        ("theorem w169465 :", "example : J.FourPointProbe ↔ ∀ (s : OnePoint K) (z z' : Z) (ξ η : Y),"),
        ("v748064", "J.probe"), (":=", ":= Iff.rfl"),
    ])
    # The arithmetic construction is represented by its finite-stage tests
    # and limits. Compare the full pair formula, before specializing to zero.
    levels = project(original(directory, "P.M75980", (22, 23)), [
        ("M.F", "LatticeFiltration L"),
    ])
    clip = project(original(directory, "P.M75980", (24, 24)), [
        ("M.F", "LatticeFiltration L"), ("v311397", "truncate"), ("v189190", "discretize"),
    ])
    integral_clip = example("P.M19127", 82, 82, "theorem w179018",
        "ProjectiveInterpolation.integral_clipRound R z", [
        ("theorem w179018", "example"), ("M.F", "LatticeFiltration L"),
    ])
    integral_moment = example("P.M19127", 105, 106, "theorem w327685.w499633",
        "ProjectiveInterpolation.IntegralLevels.firstMoment_sum h", [
        ("theorem w327685.w499633", "example"), ("M.F", "LatticeFiltration L"),
        ("v463997", "firstMoment"), ("M.v296260", "totalValue L"), ("w322504.w553964", "val"),
    ])
    # The Frobenius data in the input approximation use just the base
    # q and Q(f) = q^f. The sequence converges for every integer q > 1.
    scaled = project(original(directory, "P.M02811", (34, 34)), [
        ("def w501155", "def scaled (q : ℕ)"), ("w559729 M", "LatticeFiltration L"),
        ("Λ.Q f", "(q : ℝ≥0) ^ f"), ("Λ.q", "q"),
    ])
    scaled_error = example("P.M02811", 48, 48, "theorem w324433",
        "ProjectiveInterpolation.scaledInput_error hq f x", [
        ("theorem w324433", "example"), ("w559729 M", "LatticeFiltration L"),
        ("w501155 Λ", "scaled q"), ("M.v296260", "(totalValue L)"), ("Λ.Q f", "(q : ℝ) ^ f"),
        ("v311397", "truncate"),
    ])
    scaled_lim = example("P.M02811", 94, 94, "theorem w293448",
        "ProjectiveInterpolation.scaledInput_tendsto hq x", [
        ("theorem w293448", "example"), ("w559729 M", "LatticeFiltration L"),
        ("w501155 Λ", "scaled q"),
    ])
    finite_pair = example("P.M07097", 188, 188, "theorem w304244",
        "ProjectiveInterpolation.pair_at_stage x R hx y products moment", [
        ("theorem w304244 (D : v999155 M 2) (p : K × K) (hp : p ≠ 0)", "example"),
        ("D.v565840.v892529 p", "y"), ("D.z", "x"),
    ])
    full_pair = example("P.M12300", 76, 76, "theorem w357515", "J.interpolate_pair stages h z s", [
        ("theorem w357515", "example"), ("w926984 p", "J.interpolate"),
    ])
    dense_four = example("P.M77331", 33, 33, "theorem w169465",
        "J.four_point_of_dense realize right dense finite s z z' ξ η", [
        ("theorem w169465", "example (s : OnePoint K) (z z' : Z) (ξ η : Y)"),
        ("v748064", "J.probe"),
    ])
    frobenius = example("P.M90542", 136, 137, "theorem w551972", "score_frobenius a e N", [
        ("theorem w551972", "example"), ("w203314", "score"),
        ("(X ^ p ^ e)", "(Polynomial.X ^ p ^ e)"),
    ])
    frobenius_map = example("P.M90542", 150, 150, "theorem w901424", "projectiveMap_frobenius e", [
        ("theorem w901424", "example"), ("w689577", "projectiveMap"),
        ("(X ^ p ^ e)", "(Polynomial.X ^ p ^ e)"),
    ])
    rounded = example("P.M21198", 41, 41, "theorem w206173", "tendsto_roundedWeight ω", [
        ("theorem w206173", "example"), ("w499190", "roundedWeight"),
    ])
    # The determinant argument gives the original disjunction without
    # evenness or optimality. Retain those hypotheses for this application.
    separation = example("P.M60514", 39, 40, "theorem w353946",
        "by\n    by_cases e : projectiveMap f g = projectiveMap f' g'\n    · exact .inl e\n"
        "    · right\n      have := score_add_nonpos_of_map_ne a N h.1 h' e\n      omega", [
        ("theorem w353946 (ha", "example (_ha"), ("w203314", "score"),
        ("w912014", "Maximizes"), ("w689577", "projectiveMap"),
    ])
    score_lip = example("P.M01257", 78, 79, "theorem w875228", "score_lipschitz a a' N f g", [
        ("theorem w875228", "example"), ("w203314", "score"),
    ])
    # Compare the first two conclusions at the profile model. The moved
    # input, interpolant and geometric split are supplied by the caller.
    profile = project(original(directory, "P.M47456", (97, 99)).strip(), [
        ("w225675", "coneNorm"), ("v812354 p C x s", "y"), ("x s", "x"),
        ("C.card", "k"), ("v579514", "levelHi"), ("lo η", "levelLo η"),
    ]).removesuffix(" ∧")
    base = project(original(directory, "P.M26719", (23, 23)).strip(), [
        ("w006941 : ", ""), ("G 0", "T 0"),
    ])
    singleton = project(original(directory, "P.M99009", (105, 106)).strip(), [
        ("∀ (l : Λ)", "∀"), ("w369767", "A.uniform"), ("𝒥.comb", "U.comb"),
        ("(T l).G", "T"), (" := by", ""),
    ])
    external = example("P.M99009", 57, 59, "private theorem w198103",
        "U.split_pair_external coord cone add_eq rep j hE s", [
        ("private theorem w198103 [NeZero p] (h : w733118 p η Λ) (hp : 3 ≤ p) (l : Λ)", "example"),
        ("w131897 → ZMod (p ^ n)", "A.Ω → ZMod ((Q : ℕ) ^ n)"), ("ZMod p", "ZMod (Q : ℕ)"),
        ("w369767 (v908891 E₁ E₂)", "A.uniform (fun ω => (E₁ ω, E₂ ω))"),
        ("(w515110 T h hp).w389865", "shiftedPairCombination U"),
        ("w501155", "linePair"), ("(T l).G", "T"),
    ])
    # The variational laws replace the concrete geometric setting including its
    # mass normalization. The mean-zero condition is unused by disjoint_test.
    projective_test = example("P.M49599", 20, 26, "theorem w229568", "J.disjoint_test hd h3 a r q ξ hξ s", [
        ("theorem w229568 (hM : M.v296260 = 1)", "example"),
        ("OnePoint K", "OnePoint (AlgebraicClosure (ZMod (Q : ℕ)))"),
        ("w559729 M", "A.Fibre Q"), ("(h0 :", "(_h0 :"),
        ("(a v).v463997", "G.mean (a v)"), ("(r v).v463997", "G.mean (r v)"),
        ("(q v).v463997", "G.mean (q v)"), ("w926984 p", "J.interpolate"),
        ("w903466.w225675", "coneNorm"), ("w903466.w530770", "coneInner"),
    ])
    test = example("P.M78494", 64, 70, "theorem w624827", "test hd h3 a r q h0 ξ hξ s", [
        ("theorem w624827", "example (test : InterpolationTest I)"), ("ZMod p", "ZMod (Q : ℕ)"),
        ("W.M.F", "A.Fibre Q"), ("(a v).v463997", "G.mean (a v)"), ("(r v).v463997", "G.mean (r v)"),
        ("(q v).v463997", "G.mean (q v)"), ("v539520 T'", "I.interpolate T'"), ("v539520 T ", "I.interpolate T "),
        ("dist (a v) (ξ⁻¹ • I.interpolate T' q v)", "A.distance Q (a v) (G.scale ξ⁻¹ (I.interpolate T' q v))"),
        ("a v ⊞₂ r v", "G.add (a v) (r v)"), ("w903466.w225675", "G.norm"), ("w903466.w530770", "G.inner"),
    ])
    quadruple = example("P.M03765", 21, 22, "theorem w098123", "quad x x' y y'", [
        ("theorem w098123", "example {X : Type*} [MetricSpace X] (quad : QuadrupleInequality X)"),
    ])
    pair = example("P.M54853", 30, 30, "theorem w644385", "pair hE w713276", [
        ("theorem w644385", "example (pair : PairMarginalUniform A)"), ("w369767", "A.uniform"),
    ])
    # The header of w280393 with hK retyped to the rewritten w576916 above and
    # the remaining hypotheses as section variables.
    estimate = example("P.M78494", 217, 223, "theorem w280393",
                       "single_exchange hlocal I 𝒥 cone quad test pair hK hE w713276 hη w018422 l j hl hc hR w221876 hT s", [
        ("theorem w280393 (hK : 𝒥.w576916)", "example (hK : w576916 I 𝒥)"),
        ("v579514", "levelHi"), ("lo η", "levelLo η"), ("w938749", "tailGap"), ("v054334", "pairWeight"),
        ("ZMod p", "ZMod (Q : ℕ)"), ("+ 8 ≤ p)", "+ 8 ≤ (Q : ℕ))"), ("v539520 T", "I.interpolate T"),
        ("v532100 E α γ v", "shear Q n E α γ v"), ("v532100 E α γ s", "shear Q n E α γ s"),
        ("v489398", "levelGram"), ("v489123", "logRatio"), ("w903466.w225675", "G.norm"),
        ("w903466.w530770", "G.inner"), ("/ p ≤", "/ (Q : ℕ) ≤"),
    ])
    return "\n".join([
        """
namespace OriginalSingleExchange
open scoped NNReal BigOperators
open Function RationalAbcReading.Lifts RationalAbcReading.Preliminary RationalAbcReading.Preliminary.Exchange
open RationalAbcReading.Preliminary.Selection (LocalComposition)

section
variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
""",
        original(directory, "P.M67832", (45, 48)),
        "example : v343061 (K := AlgebraicClosure (ZMod p)) p = projectiveEmbedding p := rfl",
        "end",
        "section",
        original(directory, "P.M46990", (30, 31)),
        original(directory, "P.M78494", (17, 33)),
        """
example : w910115 (p := p) = affineNode := rfl
example : v259673 (p := p) = affineNodes := rfl
example {X : Type*} : w823154 (p := p) (X := X) = extendAffine := rfl
example : Injective (w910115 (p := p)) := affineNode_injective
example {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ v259673 T, f v (w823154 z v) = ∑ t ∈ T, f (w910115 t) (z t) :=
  sum_affineNodes T z f
end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Ω : Type} {p n : ℕ}
""",
        double,
        "example : ∀ (E : σ → Ω → ZMod (p ^ n)) α γ s t, v629579 E α γ s t = doubleShear p n E α γ s t :=",
        "  fun _ _ _ _ _ => rfl",
        """end

section
variable {A : ArithmeticData} {Q : Nat.Primes} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {G : Geometry A Q}
""",
        combination,
        "example : @w389865 = @shiftedPairCombination := rfl",
        identity,
        "example (I : Interpolation G) (U : LevelSystem G n η Λ) :",
        "    w576916 I U ↔ FibreInterpolationIdentity I U := Iff.rfl",
        "variable (I : Interpolation G) in",
        test,
        """
section
open RationalAbcReading.Lifts.MetricCone
variable [Fact (Q : ℕ).Prime] [MetricSpace (A.Fibre Q)] [MetricCone (A.Fibre Q)]
  [HadamardSpace (A.Fibre Q)] {Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation (AlgebraicClosure (ZMod (Q : ℕ))) (A.Fibre Q) Y)
""",
        projective_identity,
        """
example (U : LevelSystem G n η Λ) : projectivePair J U ↔ J.ProjectivePairIdentity U := Iff.rfl
example (U : LevelSystem G n η Λ) (cone : ConeOperations G)
    (box : ∀ x y, G.add x y = x ⊞₂ y) (post : LocalComposition A) (h : projectivePair J U) :
    w576916 (J.restrictToResidues cone box post) U :=
  J.fibre_identity cone box post U h
include J in
""",
        projective_test,
        "end",
        "end",
        "section",
        "open RationalAbcReading.Lifts.MetricCone",
        original(directory, "P.M07926", (314, 319)),
        """
example : @w339665 = @firstRow := rfl
example : @w734374 = @secondRow := rfl
section
variable {Ω X : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X] {p : ℕ}
""",
        segment,
        line_pair,
        """
example {n : ℕ} (x y : LevelOperator Ω X p n) : w392675 x y = segment x y := rfl
example {n : ℕ} (x y : LevelOperator Ω X p n) : w501155 x y = linePair x y := rfl
end

section
variable {A : ArithmeticData} {Q : Nat.Primes} [Fact (Q : ℕ).Prime] {n : ℕ}
  [MetricSpace (A.Fibre Q)] [MetricCone (A.Fibre Q)] [HadamardSpace (A.Fibre Q)]
  {Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation (AlgebraicClosure (ZMod (Q : ℕ))) (A.Fibre Q) Y)
""",
        prime_field,
        segments,
        """
example : v812354 J = J.atPrimeField := rfl
example (η l : ℝ) (T : ℕ → LevelOperator A.Ω (A.Fibre Q) Q n) :
    w387517 J η l T ↔ J.SegmentEstimates η l T := Iff.rfl
end

open Filter Topology
variable {K X Y C : Type} [MetricSpace X] [MetricCone X] [MetricSpace Y] [MetricCone Y]
  (probe : OnePoint K → X → Y → ℝ)
  (left : ∀ v x x' y, probe v x y - probe v x' y ≤ dist x x' * coneNorm y)
  (right : ∀ v x y y', probe v x y - probe v x y' ≤ coneNorm x * dist y y')
  (evaluate : OnePoint K → Y → X)
  (evalNorm : ∀ v y, coneNorm (evaluate v y) = coneNorm y)
  (evalInner : ∀ v y y', coneInner y y' ≤ coneInner (evaluate v y) (evaluate v y'))
  (sectionOf : Finset (OnePoint K) → (OnePoint K → X) → Y)
  (stage : Finset (OnePoint K) → (OnePoint K → X) → ℕ → Y)
  (limit : ∀ N z, Tendsto (stage N z) atTop (𝓝 (sectionOf N z)))
  (realize : ℕ → C → Y)
  (dense : ∀ y : Y, ∀ {ε : ℝ}, 0 < ε → ∀ k : ℕ, ∃ f ≥ k, ∃ c, dist y (realize f c) ≤ ε)
  (finite_test : ∀ (N : Finset (OnePoint K)) z, 2 ≤ N.card → ∀ v, v ∉ N → ∀ ξ : ℝ≥0,
    (N.card : ℝ) - 2 ≤ ξ → ξ ≠ 0 → ∀ k c, coneInner (stage N z k) (realize k c) / ξ ≤
      probe v (ξ⁻¹ • evaluate v (stage N z k)) (realize k c))
  (N : Finset (OnePoint K)) (z : OnePoint K → X)
include left right evalNorm evalInner limit dense finite_test
""",
        off_nodes,
        "end",
        """
section
open MeasureTheory RationalAbcReading.Lifts.MetricCone
variable (p : ℕ)
""",
        original(directory, "P.M13756", (21, 22)),
        original(directory, "P.M68397", (15, 18), (22, 28)),
        original(directory, "P.M83176", (71, 72)),
        """
example : w485894 p = ValidProfile p := rfl
example : w099946 p = logMeasure p := rfl
example : w609296 = windowProfile := rfl
example : w991658 = onProfile := rfl
example : w942415 = offProfile := rfl
""",
        moments,
        split,
        """
section
variable {Z : Type} [MetricSpace Z] [MetricCone Z]
  (D E : ProfileDirection p Z) {a b a' b' : ℝ → ℝ≥0}
""",
        ray_distance,
        """
variable [HadamardSpace Z] (orth : ∀ {u v}, ValidProfile p u → ValidProfile p v → coneInner (D.point u) (E.point v) = 0)
include orth in
""",
        product_distance,
        "end",
        """
section
variable {K Z Y : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K Z Y)
  (N : Finset (OnePoint K)) (z : OnePoint K → Z) (s : OnePoint K)
""",
        shift_example(31, 32, "w275538", "J.interpolate_orthogonal N z s hn hk"),
        shift_example(57, 58, "w406516", "J.interpolate_shift N z s hn hk a"),
        base_predicates,
        """
variable {n₀ n₀' n₁ n₁' x y : Z}
example : v033979 n₀ n₀' n₁ n₁' ↔ BaseDirections n₀ n₀' n₁ n₁' :=
  ⟨fun t => ⟨t.w485235, t.w542027, t.keep⟩, fun t => ⟨t.first, t.second, t.keep⟩⟩
example : w632332 n₀ n₀' n₁ n₁' x = InBoth n₀ n₀' n₁ n₁' x := rfl
variable (T : BaseDirections n₀ n₀' n₁ n₁')
include T
""",
        *base_examples,
        shift_base,
        "end",
        """
namespace Response
variable {k : ℕ} {S : Type} (R : ScalarResponse k S) (s t : S)
""",
        original(directory, "P.M82173", (13, 13)),
        response,
        """
example : hom = rescaleProfile := rfl
example : v929462 R = R.common := rfl
example : w938749 R s t = R.extra s t := rfl
variable {γ : ℝ → ℝ≥0} {μ : ℝ}
include R s in
""",
        response_split,
        """
variable {X : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X]
""",
        original(directory, "P.M28661", (28, 28)),
        """
variable [Fintype S] {Z : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  (D : S → ProfileDirection p Z)
""",
        field,
        """
example : field (p := p) (s := s) (t := t) (D := D) (hom R.common γ) (fun u => hom (R.extra s u) γ) = R.responseField D s t γ := rfl
variable (z : Z) (hγ : ValidProfile p γ)
  (orth : ∀ {a b}, ValidProfile p a → ValidProfile p b → coneInner ((D s).point a) ((D t).point b) = 0)
  (field_eq : z = R.responseField D s t γ)
include hγ orth field_eq in
""",
        field_split,
        "end Response",
        """
section
variable [Fact p.Prime] {K Z Y : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  [MetricSpace Y] [MetricCone Y] {y y' : Z}
""",
        slide,
        """
section
variable {S : Type} {D : S → ProfileDirection p Z} {γ : ℝ → ℝ≥0} (A : DualSlice D γ)
  (hγ : ValidProfile p γ) (ort : OrthogonalDirections D)
include hγ ort
""",
        center_eq,
        "variable {s t : S}",
        center_opp,
        "end",
        """
variable (J : ProjectiveInterpolation K Z Y) (e : OnePoint (ZMod p) ↪ OnePoint K)
  (N : Finset (OnePoint (ZMod p))) (D : OnePoint (ZMod p) → ProfileDirection p Z)
  {γ : ℝ → ℝ≥0} (hγ : ValidProfile p γ) (orth : OrthogonalDirections D)
  (frames : ∀ I : Set ℝ, MeasurableSet I →
    ∃ F : IndicatorFrame D (I.indicator Real.toNNReal), J.ThreeNodeFixed e F.centered)
include hγ orth frames in
""",
        centered_split,
        "variable (four : J.FourPointProbe) (pair : J.PairFormula)",
        four_point,
        "include four in",
        sharp,
        "include hγ orth four pair in",
        threshold_split,
        "end",
        """
section
open Filter Topology
open RationalAbcReading.LocalGeometry.LinearSystems RationalAbcReading.Lifts.MetricCone
variable {L : Type} [CompleteValuedLattice L]
""",
        levels,
        clip,
        integral_clip,
        integral_moment,
        scaled,
        """
example : w381057 (L := L) = ProjectiveInterpolation.clipRound := rfl
example : scaled (L := L) = ProjectiveInterpolation.scaledInput := rfl
variable {q : ℕ} (hq : 1 < q)
include hq in
""",
        scaled_error,
        "include hq in",
        scaled_lim,
        """
example : w327685 (L := L) = ProjectiveInterpolation.IntegralLevels := rfl
variable (x : Fin 2 → LatticeFiltration L) (R : Fin 2 → ℕ)
  (hx : ∀ v, w327685 (x v) (R v)) (y : LatticeFiltration L)
  (products : ∀ j : Fin 2 → ℕ, (⨅ v, (x v).step (R v - j v)) ≤ y.step (∑ v, (R v - j v : ℝ)))
  (moment : y.firstMoment ≤ ∑ v, (x v).firstMoment)
include hx products moment in
""",
        finite_pair,
        """
variable {K Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation K (LatticeFiltration L) Y) (stages : J.HasPairStages)
  (z : OnePoint K → LatticeFiltration L) (s : OnePoint K)
include stages in
""",
        full_pair,
        "end",
        """
section
open RationalAbcReading.Lifts.MetricCone
variable {K Z Y C : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K Z Y) (realize : ℕ → C → Y)
  (right : ∀ v x y y', J.probe v x y - J.probe v x y' ≤ coneNorm x * dist y y')
  (dense : ∀ y y', ∀ ε : ℝ, 0 < ε → ∃ f c c',
    dist y (realize f c) ≤ ε ∧ dist y' (realize f c') ≤ ε)
  (finite : ∀ v z z' f c c',
    (J.probe v z (realize f c) - J.probe v z' (realize f c)) -
      (J.probe v z (realize f c') - J.probe v z' (realize f c')) ≤
        dist z z' * dist (realize f c) (realize f c'))
include right dense finite in
""",
        dense_four,
        "end",
        """
section
open RationalAbcReading.Preliminary.Exchange.ProjectiveScore
variable {p : ℕ} [Fact p.Prime] {K Z Y : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K Z Y) (e : OnePoint (ZMod p) ↪ OnePoint K)
""",
        transfer_rescale,
        transfer_approx,
        transfer_full,
        """
open RationalAbcReading.LocalGeometry.LinearSystems
variable {T : Finset (OnePoint (ZMod p))} {S : OnePoint K → Z} {B : Set Z}
""",
        half_mesh,
        fixed_three,
        fixed_scaled,
        "end",
        """
section
open RationalAbcReading.Lifts.MetricCone RationalAbcReading.LocalGeometry.LinearSystems
open RationalAbcReading.Preliminary.Exchange.ProjectiveScore LatticeFiltration
variable {A K Y : Type} [CompleteValuedLattice A] [MetricSpace Y] [MetricCone Y]
  {Y' : A → Type} [∀ O, MetricSpace (Y' O)] [∀ O, MetricCone (Y' O)]
  (J : ProjectiveInterpolation K (LatticeFiltration A) Y)
  (I : ∀ O : A, ProjectiveInterpolation K (LatticeFiltration (Set.Icc O ⊤)) (Y' O))
  (N : Finset (OnePoint K)) (z : OnePoint K → LatticeFiltration A) (s : OnePoint K)
  (mono : J.PreservesSteps) (mono' : ∀ O, (I O).PreservesSteps)
  (lax : J.QuotientOrder I) (four : J.FourPointProbe) (four' : ∀ O, (I O).FourPointProbe)
""",
        first_moment,
        indicator_pair,
        truncate_sum,
        quotient_contract,
        quotient_smul,
        quotient_box,
        "include mono in",
        bounded_output,
        "include mono mono' lax in",
        quotient_sq,
        "include mono mono' lax four four' in",
        quotient_small,
        """
variable {p : ℕ} [Fact p.Prime] (e : OnePoint (ZMod p) ↪ OnePoint K)
  (L : OnePoint K → LatticeFiltration A) (B : Set (LatticeFiltration A))
  (small : ∀ ε > 0, ∃ O : A, ValuedLattice.val O ≤ ε ∧
    (I O).TransferLaw e (fun v => restrictInterval O ⊤ (L v)) (restrictInterval O ⊤ '' B))
include mono mono' lax four four' small in
""",
        quotient_fibre,
        "end",
        """
namespace Scores
open Polynomial Filter Topology RationalAbcReading.Preliminary.Exchange.ProjectiveScore
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}
""",
        score_lip,
        separation,
        """
variable [Fact p.Prime]
""",
        original(directory, "P.M21198", (14, 14)),
        "example : w499190 = roundedWeight := rfl",
        rounded,
        frobenius,
        frobenius_map,
        "end Scores",
        """
example {η l : ℝ} (h : w478944 p η l) {X : Type} [MetricSpace X] [MetricCone X] {x y : X}
    {k : ℕ} {α : ℝ≥0} (hα : α ≤ 1) (hk : 2 * Real.exp (v489123 η) ≤ k * α)
    (model : HasProfileSplit p k ((lo η l).toNNReal • α • w609296 η l) x y) :
""",
        "    " + profile + " :=",
        """  HasProfileSplit.estimates h.w512593 h.w173977 (show 0 < l by linarith [h.w079641])
    (window_subset h.w173977 h.w079641 h.lp) hα hk model
end

section
open RationalAbcReading.Lifts.MetricCone
variable {A : ArithmeticData} {Q : Nat.Primes} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {G : Geometry A Q}
  [MetricSpace (A.Fibre Q)] [MetricCone (A.Fibre Q)] [HadamardSpace (A.Fibre Q)]
  (U : LevelSystem G n η Λ) (l : Λ) (T : ℕ → LevelOperator A.Ω (A.Fibre Q) Q n)
""",
        "example : U.Represents l T ↔ (" + base + ") ∧ " + singleton + " := Iff.rfl",
        """
variable (coord : ResidueSampling.fromArithmetic A = ResidueSampling.Coordinates.experiment)
  (cone : ConeOperations G) (add_eq : ∀ x y, G.add x y = x ⊞₂ y) (rep : U.Represents l T)
include coord cone add_eq rep
""",
        external,
        "end",
        quadruple,
        """
section
variable {A : ArithmeticData} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {R : Type} [CommRing R] [Fintype R]
  {E : σ → A.Ω → R}
""",
        pair,
        """end

section
variable {A : ArithmeticData} {Q : Nat.Primes} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {G : Geometry A Q}
  (hlocal : LocalComposition A) (I : Interpolation G) (𝒥 : LevelSystem G n η Λ)
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {E : σ → A.Ω → ZMod ((Q : ℕ) ^ n)}
  (hE : A.uniform fun ω δ => E δ ω) (w713276 : α ≠ γ)
  [MetricSpace (A.Fibre Q)] [MetricCone (A.Fibre Q)] [HadamardSpace (A.Fibre Q)] (cone : ConeOperations G)
  (quad : QuadrupleInequality (A.Fibre Q)) (test : InterpolationTest I) (pair : PairMarginalUniform A)
include hlocal hE w713276 cone quad test pair
""",
        estimate,
        "end\nend OriginalSingleExchange",
    ])


def comparisons(directory):
    # Recreate just the original definitions in their own namespaces. Omit the
    # imports and unused sections, leaving the mathematical statements unchanged.
    frame = original(directory, "Q.M32042", (7, 9), (32, 33), (48, 56), (83, 83), (114, 114))
    support = original(directory, "P.M53904", (8, 63), (72, 72))
    # This unused namespace opening would require importing number field theory.
    target = original(directory, "Statements.AbcInequalityRationals").removeprefix("import Mathlib\n").replace(
        "open NumberField Height IsDedekindDomain Real Module\n", "", 1
    )
    return "\n".join([original(directory, "P.M82031").removeprefix("import Mathlib\n"),
                      saturation_comparisons(directory),
                      metric_lifts_comparisons(directory), lift_scale_comparisons(directory),
                      coordinate_definitions(directory), frame, certificate_definitions(directory), support,
                      abc_certificate(directory), COMPARE_WEIGHTS, target, COMPARE_ABC,
                      coordinate_isolation_comparisons(directory),
                      representation_comparisons(directory),
                      strict_operator_comparisons(directory),
                      conjugated_coordinate_comparisons(directory),
                      negative_filtration_comparisons(directory),
                      elimination_comparisons(directory), uniform_comparisons(directory),
                      multislot_comparisons(directory),
                      omitted_coordinate_comparisons(directory),
                      level_zero_derivative_comparisons(directory),
                      preliminary_comparisons(directory), fixed_comparisons(directory),
                      grid_transport_comparisons(directory),
                      terminal_comparisons(directory), product_weight_comparisons(directory),
                      product_comparisons(directory), full_transfer_comparisons(),
                      local_assembly_comparisons(directory), rule_sizes_comparisons(directory),
                      size_construction_comparisons(directory),
                      from_witness_comparisons(directory),
                      rank_selection_comparisons(directory),
                      integer_supply_comparisons(directory),
                      potential_comparisons(directory),
                      residue_sampling_comparisons(directory),
                      coordinate_experiment_comparisons(directory),
                      level_comparisons(directory),
                      local_estimate_comparisons(directory), local_arithmetic_comparisons(directory),
                      stage_lift_comparisons(directory),
                      single_exchange_comparisons(directory)])


# The imports and module headers are replaced by the reading edition's
# standalone imports. These modules are in dependency order.
WEIGHT_MODULES = (
    "P.M14500", "P.M82031", "P.M60500", "P.M96790", "P.M70114", "P.M76242", "P.M74503", "P.M35664",
    "P.M53904", "Q.M49862", "Q.M31110", "Q.M54411", "P.M09440", "P.M48633", "P.M03202", "P.M66244",
    "P.M26744", "P.M84377", "P.M68349", "P.M42692", "P.M21827", "P.M29515",
    "P.M55483", "P.M29792", "P.M58921",
    "P.M63695", "P.M94397", "P.M53227", "P.M03901",
    "P.M50915", "P.M84465", "P.M32309", "P.M13835", "P.M38660",
    "P.M48219", "P.M13441", "P.M30284",
    "P.M42316", "P.M65465", "P.M41035", "P.M77618", "P.M12917", "P.M10113", "P.M34862",
    "P.M04207", "P.M89446", "P.M59107",
)

# Resolve private declarations in both versions. Compare all types with
# matching universe parameters. For definitions, also compare the terms.
CHECK_PAIRS = """
open Lean Meta in
set_option maxHeartbeats 8000000 in
run_meta do
  let env ← getEnv
  let priv := env.constants.fold (init := ({} : NameMap Name)) (fun r n _ =>
    if let Option.some n' := privateToUserName? n then r.insert n' n else r)
  -- The elaborator can stop at distinct recursive helpers even when their
  -- bodies reduce to the same term. Let the kernel decide such closed pairs.
  let same (a b : Expr) : MetaM Bool := do
    if ← isDefEq a b then return true
    return Lean.Kernel.isDefEqGuarded env {} a b
  let names : Array (Name × Name) := #[PAIRS]
  let mut definitions : Nat := 0
  for (a, b) in names do
    let a := (priv.find? a).getD a
    let b := (priv.find? b).getD b
    let source ← getConstInfo a
    let reading ← getConstInfo b
    let params := source.levelParams.map Level.param
    let ty := reading.type.instantiateLevelParams reading.levelParams params
    unless ← same source.type ty do
      throwError "Different types for {a} and {b}"
    if source.isDefinition then
      definitions := definitions + 1
      unless ← same (mkConst a params) (mkConst b params) do
        throwError "Different values for {a} and {b}"
  logInfo m!"Matched {names.size} declaration types and {definitions} definitions and abbreviations"
"""


DECLARATION = re.compile(
    r"^(?:private |local )?(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive|class|instance)"
    r"(?: \(priority := \w+\))? ([\w.']+)"
)
SCOPE = re.compile(r"(?:(?:noncomputable|@\[expose\] public) )?(namespace|section|end)(?: ([\w.']+))?")


def declarations(file, text):
    """Index the line-oriented declarations and scopes used in the source maps."""
    # These files have single-line comments and non-nested module doc comments.
    text = re.sub(r"--[^\n]*|/-.*?-/", lambda m: "\n" * m[0].count("\n"), text, flags=re.S)
    scopes, result = [], {}
    for number, line in enumerate(text.splitlines(), 1):
        line = line.strip()
        if scope := SCOPE.fullmatch(line):
            command, label = scope.groups()
            if command == "namespace" and not label:
                raise SystemExit(f"{file}:{number}: missing namespace name")
            if command == "end":
                if not scopes or (label and label != scopes[-1][1]):
                    raise SystemExit(f"{file}:{number}: unmatched {line}")
                scopes.pop()
            else:
                # Sections must be popped at 'end' but do not qualify names.
                scopes.append((command, label))
        elif head := DECLARATION.match(line):
            prefix = [name for command, name in scopes if command == "namespace"]
            result[str(number)] = (head[1], ".".join([*prefix, head[2]]))
    return result


def check_reference(index, file, line, kind, name):
    if not line or not re.fullmatch(r"[1-9][0-9]*", line):
        raise SystemExit(f"{file}: expected a positive declaration line for {name}, got {line!r}")
    actual = index.get(line)
    if actual is None:
        raise SystemExit(f"{file}:{line}: no declaration for {name}")
    if actual != (kind, name):
        raise SystemExit(f"{file}:{line}: expected {kind} {name}, found {actual[0]} {actual[1]}")


def declaration_pairs(source):
    """Check the file and line references before looking up fully qualified Lean names."""
    return checked_pairs(source, "weighted-count.tsv", WEIGHT_MODULES)


def checked_pairs(source, table, complete_modules=None, *, reading_abbrevs=()):
    """Check both ends of each mapping. Only some maps cover entire source modules."""
    sources = {module: declarations(module, source(module)) for module in complete_modules or ()}
    drafts = {}
    pairs = []
    seen, readings = set(), set()
    with (ROOT / "data" / table).open(encoding="utf-8") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            module, line = row["source_module"], row["source_line"]
            if row["project"] != "project-11" or (complete_modules is not None and module not in sources):
                raise SystemExit(f"Unknown source in {table}: {module}")
            if module not in sources:
                sources[module] = declarations(module, source(module))
            if (module, line) in seen:
                raise SystemExit(f"Repeated source in {table}: {module}:{line}")
            a, b = row["source_name"], row["reading_name"]
            check_reference(sources[module], module, line, row["kind"], a)
            file = row["reading_file"]
            if file not in drafts:
                path = (ROOT / file).resolve()
                if path.suffix != ".lean" or not path.is_relative_to(ROOT):
                    raise SystemExit(f"Expected a project Lean file for {b}, got {file}")
                drafts[file] = declarations(file, path.read_text(encoding="utf-8"))
            # Explicitly listed def → abbrev readings still undergo both type and value checks.
            kind = "abbrev" if row["kind"] == "def" and b in reading_abbrevs else row["kind"]
            check_reference(drafts[file], file, row["reading_line"], kind, b)
            if b in readings:
                raise SystemExit(f"Repeated reading declaration in {table}: {b}")
            readings.add(b)
            seen.add((module, line))
            pairs.append(f"(`{a}, `{b})")
    if complete_modules is not None:
        expected = {(mod, i) for mod, index in sources.items() for i in index}
        if seen != expected:
            raise SystemExit(f"Missing or extra source rows in data/{table}")
    return pairs


# P.M59107 quantifies over a box and its thirteen conditions. Match the
# record declarations before sharing the types in this replay. The main
# local-estimate comparison still checks the two distinct box types.
BOX_FIELDS = {
    "w421817": "ε_small", "w339360": "width_eq", "w641148": "width_lower",
    "w722946": "A_pos", "w492416": "radius_lower", "w543108": "second_flat",
    "w884229": "reflected_flat", "w356112": "s_nonneg", "w938749": "s_upper",
}


def share_box_records(directory, estimates):
    def source(start, stop):
        return original(directory, "P.M31764", (start, stop)).strip()

    root = ROOT / "RationalAbc/LocalEstimate"
    box = source(25, 32)
    if box.replace("w478944", "BoxParameters") not in (root / "Parameters.lean").read_text(encoding="utf-8"):
        raise SystemExit("The box record differs from P.M31764")
    names = {**BOX_FIELDS, "v364617": "IsGood", "w733344": "gaussianPairs",
             "w040854": "secondCylinder", "w533395": "reflectedCylinder"}
    good = re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), source(43, 58))
    if good not in (root / "FlatBoxes.lean").read_text(encoding="utf-8"):
        raise SystemExit("The box conditions differ from P.M31764")
    shared = "abbrev w478944 := RationalAbcReading.LocalEstimate.BoxParameters"
    return estimates.replace(box, shared) + "\n".join([
        "\nnamespace w357961.w560388.w779380", "open scoped NNReal",
        source(17, 17), source(21, 21), source(34, 37), source(41, 42),
        "abbrev v364617 (j : B → ℕ) (κ : ℝ) := RationalAbcReading.LocalEstimate.BoxParameters.IsGood P j κ",
        "end w478944", "end w357961.w560388.w779380",
    ])


def all_weights(directory):
    """Replay the archived modules with just the supporting definitions and lemmas they use."""
    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    # A second structure declaration would create a distinct Lean type. Share
    # the translated one only after checking that its text differs by a rename.
    structure = excerpt("Q.M32042", (17, 20)).replace("w560912", "Filtration")
    if structure not in (ROOT / "RationalAbc/Weights/Filtration.lean").read_text(encoding="utf-8"):
        raise SystemExit("The filtration structure differs from Q.M32042")
    parts = [
        "import RationalAbc\nimport Lean\nnoncomputable section",
        coordinate_definitions(directory),
        share_box_records(directory, local_estimate_comparisons(directory)),
        excerpt("P.M01690", (8, 9), (13, 13), (33, 50), (277, 277)),
        excerpt("P.M28137", (8, 26), (34, 47), (51, 85), (88, 88),
                (90, 104), (109, 120), (436, 436)),
        excerpt("P.M90144", (8, 8), (76, 76), (113, 113)),
        excerpt("Q.M32042", (7, 9)),
        "abbrev w560912 (S : Type*) [CommRing S] := RationalAbcReading.WeightedCount.Support.Filtration S",
        excerpt("Q.M32042", (32, 39), (48, 56), (83, 83), (114, 114)),
        excerpt("Q.M18194", (7, 34), (230, 260), (275, 323), (325, 325)),
        excerpt("Q.M15210", (7, 11), (23, 28), (36, 54), (67, 75), (81, 86), (109, 121), (247, 247)),
    ]
    for module in WEIGHT_MODULES:
        parts.append(re.sub(r"^(?:module|(?:public )?import [\w.]+|@\[expose\] public section)\n",
                            "", original(directory, module), flags=re.M))
        if module == "P.M89446":
            # The volume and counting arguments do not use the two lattice namespaces.
            parts[-1] = parts[-1].replace("open w322504 v747052\n", "")
            parts.insert(-1, excerpt("P.M31764", (11, 11), (17, 17), (61, 62), (83, 83), (167, 167)))
            parts.append(CHECK_PAIRS.replace("PAIRS", """
    (`w357961.w560388.w779380.w799124, `RationalAbcReading.LocalEstimate.cutSimplex),
    (`w357961.w560388.w779380.w790592, `RationalAbcReading.LocalEstimate.simplex),
    (`w357961.w560388.w779380.w088082, `RationalAbcReading.LocalEstimate.gridDepth)"""))
        if module == "P.M59107":
            # Constructor fields are named explicitly in the last theorem.
            text = parts[-1].replace("open w322504 v747052\n", "")
            # In the last two slice estimates the hypotheses now refer to
            # the shared record's versions of pairSum and y.
            text = text.replace("w340883, abs_le]", "RationalAbcReading.LocalEstimate.pairSum, abs_le]")
            text = text.replace("w340883, w478944.y, abs_le]", "RationalAbcReading.LocalEstimate.pairSum, "
                                "RationalAbcReading.LocalEstimate.BoxParameters.y, abs_le]")
            parts[-1] = re.sub(r"\b\w+\b", lambda m: BOX_FIELDS.get(m[0], m[0]), text)
            parts.append(CHECK_PAIRS.replace("PAIRS", """
    (`w357961.w560388.w779380.v957874, `RationalAbcReading.LocalEstimate.weightedSum),
    (`w357961.w560388.w779380.w478944.w178482, `RationalAbcReading.LocalEstimate.BoxParameters.outerRegion),
    (`w357961.w560388.w779380.w478944.w179815, `RationalAbcReading.LocalEstimate.BoxParameters.outerTail),
    (`w357961.w560388.w779380.w478944.w040854, `RationalAbcReading.LocalEstimate.BoxParameters.secondCylinder),
    (`w357961.w560388.w779380.w478944.w533395, `RationalAbcReading.LocalEstimate.BoxParameters.reflectedCylinder)"""))
            parts.append(excerpt("P.M21260", (14, 14), (23, 28)) + "\nend w357961.w560388")
            parts.append(CHECK_PAIRS.replace("PAIRS", """
    (`w357961.w560388.w865349, `RationalAbcReading.LocalEstimate.eventually_below_cube)"""))
        if module == "P.M35664":
            # Confine its `open Real` to the original file. The π notation
            # would otherwise mask the linear map named π in P.M62496.
            parts[-1] = "section\n" + parts[-1] + "\nend"
        if module == "P.M82031":
            parts.append(certificate_definitions(directory))
        if module == "P.M53904":
            parts.append(abc_certificate(directory))
        if module == "P.M26744":
            # Additional lemmas used in the passage from support to vanishing.
            parts.extend([
                excerpt("Q.M43683", (7, 27), (38, 38), (184, 184)),
                excerpt("Q.M97701", (7, 12), (24, 34), (38, 46), (61, 67)),
                excerpt("P.M44118", (8, 35), (41, 53), (63, 106), (108, 166),
                        (171, 197), (213, 226), (242, 270), (277, 292), (358, 358)),
                excerpt("P.M28137", (8, 11), (87, 88), (122, 125), (135, 201), (216, 235),
                        (244, 265), (274, 294), (329, 363), (434, 436)),
                excerpt("P.M01690", (8, 9), (13, 13), (33, 33), (94, 105), (277, 277)),
                excerpt("P.M81211", (7, 63), (90, 94), (99, 108), (118, 126), (137, 161), (174, 174)),
                excerpt("P.M04901", (6, 34), (87, 87), (188, 188)),
                excerpt("P.M67784", (6, 14), (22, 23), (42, 44), (133, 133)),
                excerpt("P.M34780", (8, 37), (106, 111), (126, 126)),
            ])
        if module == "P.M29515":
            parts.extend([
                local_arithmetic_comparisons(directory),
                excerpt("P.M87160", (6, 8), (11, 15)),
                "end w403962.v823908",
                excerpt("P.M81580", (10, 33)),
                "end w403962.v823908",
                excerpt("P.M08473", (8, 11), (34, 45), (69, 72), (132, 132)),
                excerpt("P.M58801", (9, 12), (34, 38), (56, 61), (156, 162)),
                # P.M41697 is present in full, so use the original export list.
                excerpt("P.M46214", (3, 9)),
            ])
    # These bridges need only the original declarations already replayed.
    # Run them at the original types without importing the full integration.
    for bridge in ("AuxiliaryPolynomial", "Construction", "PolynomialBounds", "PointWeights", "Contradiction",
                   "WeightTransfer", "SubstitutionWeights", "CoordinateSubstitution", "FactorMembership",
                   "FirstStage", "SecondStage"):
        parts.append(integration_proof(bridge))
    # Check the original order of the six arguments in P.M51623, line 29.
    parts.append("""
open RationalAbcReading.Original in
example : w439130.w564828.w747859 :=
  second_stage_membership weight_transfer
    (first_stage_membership weight_transfer (factor_membership coordinate_substitution substitution_weights))
""")
    pairs = declaration_pairs(lambda module: original(directory, module))
    parts.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        help="directory containing Arithmetic parts 10 and 11")
    parser.add_argument("--all-weights", action="store_true",
                        help="also replay the indexed project 11 modules "
                             "and check the declaration map")
    args = parser.parse_args()
    if args.all_weights and not args.directory:
        parser.error("--all-weights requires the directory containing parts 10 and 11")
    code = "import RationalAbc\nimport Lean.Util.CollectAxioms\n" + AUDIT
    if args.directory:
        code += comparisons(args.directory)
    subprocess.run(["lake", "build", "RationalAbc"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8",
                   cwd=ROOT, check=True)
    if args.all_weights:
        subprocess.run(["lake", "env", "lean", "--stdin"], input=all_weights(args.directory),
                       encoding="utf-8", cwd=ROOT, check=True)
    if args.directory:
        print("Matched project 11 weighted counts, polynomial support, auxiliary polynomial, "
              "local scale, height, Gaussian bounds, division, congruence and translated span, "
              "elimination inputs, certificates, preliminary and fixed-system reductions, "
              "product and terminal transfers, size witnesses, residue sampling, integer frames and rank selection, "
              "weighted point, both membership stages, radical bound, pointwise transfer and public abc conclusion.")
    else:
        print("Source comparisons skipped. Pass the directory containing archives 10 and 11.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
