import OuterComparison.OrderCut
import OuterComparison.OrderCutContinuity
import OuterComparison.OrderCutGroups
import OuterComparison.OrderCutLabels
import OuterComparison.OrderCutLimit
import OuterComparison.OrderCutPair
import OuterComparison.OrderCutPartition
import OuterComparison.OrderCutPower
import OuterComparison.OrderCutResidual
import OuterComparison.OrderCutScale
import OuterComparison.OrderCutTest
import OuterComparison.OuterAllocation
import OuterComparison.OuterBinary
import OuterComparison.OuterBlocks
import OuterComparison.OuterControl
import OuterComparison.OuterCriterion
import OuterComparison.OuterCut
import OuterComparison.OuterCutGroups
import OuterComparison.OuterCutProjection
import OuterComparison.OuterCutRatio
import OuterComparison.OuterCutSupport
import OuterComparison.OuterDirected
import OuterComparison.OuterDirectedBound
import OuterComparison.OuterDirectedGroups
import OuterComparison.OuterEquivalence
import OuterComparison.OuterFinite
import OuterComparison.OuterGeometry
import OuterComparison.OuterGroups
import OuterComparison.OuterLimit
import OuterComparison.OuterMinimum
import OuterComparison.OuterNested
import OuterComparison.OuterOptimum
import OuterComparison.OuterOrder
import OuterComparison.OuterOrdinary
import OuterComparison.OuterPower
import OuterComparison.OuterPowerDisjoint
import OuterComparison.OuterPowerRate
import OuterComparison.OuterPrepare
import OuterComparison.OuterPrepareBound
import OuterComparison.OuterPrepareClass
import OuterComparison.OuterPrepareDistance
import OuterComparison.OuterPrepareMany
import OuterComparison.OuterPrepareSlack
import OuterComparison.OuterPure
import OuterComparison.OuterReduction
import OuterComparison.OuterRegister
import OuterComparison.OuterSlice

#print axioms QuantumCommon.OuterAllocation
#print axioms QuantumCommon.OuterCheck
#print axioms QuantumCommon.OuterClasses
#print axioms QuantumCommon.OuterDisjoint
#print axioms QuantumCommon.OuterFeasible
#print axioms QuantumCommon.OuterFrame
#print axioms QuantumCommon.OuterModel
#print axioms QuantumCommon.OuterNear
#print axioms QuantumCommon.OuterNested
#print axioms QuantumCommon.OuterPairs
#print axioms QuantumCommon.OuterProjection
#print axioms QuantumCommon.OuterReturn
#print axioms QuantumCommon.OuterRows
#print axioms QuantumCommon.OuterRule
#print axioms QuantumCommon.OuterSlopes
#print axioms QuantumCommon.OuterTagged
#print axioms QuantumCommon.OuterTest
#print axioms QuantumCommon.outerBlocks
#print axioms QuantumCommon.outerBounds
#print axioms QuantumCommon.outerCandidate
#print axioms QuantumCommon.outerCap
#print axioms QuantumCommon.outerCommonBlocks
#print axioms QuantumCommon.outerDomain
#print axioms QuantumCommon.outerError
#print axioms QuantumCommon.outerFixed
#print axioms QuantumCommon.outerGap
#print axioms QuantumCommon.outerInside
#print axioms QuantumCommon.outerLabel
#print axioms QuantumCommon.outerLevels
#print axioms QuantumCommon.outerMass
#print axioms QuantumCommon.outerMix
#print axioms QuantumCommon.outerPairs
#print axioms QuantumCommon.outerPart
#print axioms QuantumCommon.outerPower
#print axioms QuantumCommon.outerRegister
#print axioms QuantumCommon.outerSampleP
#print axioms QuantumCommon.outerSampleQ
#print axioms QuantumCommon.outerThreshold
#print axioms QuantumCommon.outerUniform
#print axioms QuantumCommon.outerWords
#print axioms QuantumCommon.outer_absolute_witness
#print axioms QuantumCommon.outer_allocation_sdp
#print axioms QuantumCommon.outer_allocation_test
#print axioms QuantumCommon.outer_anchor_annihilate
#print axioms QuantumCommon.outer_anchor_equivalence
#print axioms QuantumCommon.outer_binary_blocks
#print axioms QuantumCommon.outer_binary_fixed
#print axioms QuantumCommon.outer_binary_floor
#print axioms QuantumCommon.outer_binary_necessary
#print axioms QuantumCommon.outer_binary_register
#print axioms QuantumCommon.outer_binary_test
#print axioms QuantumCommon.outer_blocks_gap
#print axioms QuantumCommon.outer_blocks_necessary
#print axioms QuantumCommon.outer_blocks_test
#print axioms QuantumCommon.outer_bound_iff
#print axioms QuantumCommon.outer_bound_tests
#print axioms QuantumCommon.outer_candidate_improve
#print axioms QuantumCommon.outer_candidate_origin
#print axioms QuantumCommon.outer_candidate_state
#print axioms QuantumCommon.outer_cap_test
#print axioms QuantumCommon.outer_classes
#print axioms QuantumCommon.outer_closed_transfer
#print axioms QuantumCommon.outer_common_allocation
#print axioms QuantumCommon.outer_common_blocks_near
#print axioms QuantumCommon.outer_common_near
#print axioms QuantumCommon.outer_common_nested
#print axioms QuantumCommon.outer_common_optimum
#print axioms QuantumCommon.outer_comparison
#print axioms QuantumCommon.outer_complement
#print axioms QuantumCommon.outer_complement_psd
#print axioms QuantumCommon.outer_complete
#print axioms QuantumCommon.outer_complete_distance
#print axioms QuantumCommon.outer_control
#print axioms QuantumCommon.outer_control_blocks
#print axioms QuantumCommon.outer_criterion
#print axioms QuantumCommon.outer_cut
#print axioms QuantumCommon.outer_cut_cp
#print axioms QuantumCommon.outer_cut_example
#print axioms QuantumCommon.outer_cut_groups
#print axioms QuantumCommon.outer_cut_kraus
#print axioms QuantumCommon.outer_cut_map
#print axioms QuantumCommon.outer_cut_perp
#print axioms QuantumCommon.outer_cut_projection
#print axioms QuantumCommon.outer_cut_projection_unique
#print axioms QuantumCommon.outer_cut_ratio
#print axioms QuantumCommon.outer_cut_ratio_error
#print axioms QuantumCommon.outer_cut_reduce
#print axioms QuantumCommon.outer_cut_support
#print axioms QuantumCommon.outer_cut_trace
#print axioms QuantumCommon.outer_directed_bound
#print axioms QuantumCommon.outer_directed_comparison
#print axioms QuantumCommon.outer_directed_groups
#print axioms QuantumCommon.outer_directed_pair
#print axioms QuantumCommon.outer_disjoint_blocks
#print axioms QuantumCommon.outer_disjoint_classes
#print axioms QuantumCommon.outer_disjoint_frame
#print axioms QuantumCommon.outer_disjoint_gap
#print axioms QuantumCommon.outer_disjoint_middle
#print axioms QuantumCommon.outer_disjoint_rate
#print axioms QuantumCommon.outer_disjoint_test
#print axioms QuantumCommon.outer_disjoint_words
#print axioms QuantumCommon.outer_distance_bounds
#print axioms QuantumCommon.outer_distance_norm
#print axioms QuantumCommon.outer_distance_square
#print axioms QuantumCommon.outer_distance_zero
#print axioms QuantumCommon.outer_domain_compact
#print axioms QuantumCommon.outer_error_formula
#print axioms QuantumCommon.outer_exact_return
#print axioms QuantumCommon.outer_exists
#print axioms QuantumCommon.outer_factor
#print axioms QuantumCommon.outer_finite_criterion
#print axioms QuantumCommon.outer_fixed_blocks
#print axioms QuantumCommon.outer_from_exact
#print axioms QuantumCommon.outer_gap_attained
#print axioms QuantumCommon.outer_gap_lower
#print axioms QuantumCommon.outer_gap_test
#print axioms QuantumCommon.outer_group_closed
#print axioms QuantumCommon.outer_group_criterion
#print axioms QuantumCommon.outer_group_exact
#print axioms QuantumCommon.outer_group_factor
#print axioms QuantumCommon.outer_group_fix
#print axioms QuantumCommon.outer_group_measure
#print axioms QuantumCommon.outer_group_origin
#print axioms QuantumCommon.outer_group_reduce
#print axioms QuantumCommon.outer_group_rule
#print axioms QuantumCommon.outer_group_state
#print axioms QuantumCommon.outer_group_test
#print axioms QuantumCommon.outer_group_test_of_rule
#print axioms QuantumCommon.outer_inside_range
#print axioms QuantumCommon.outer_label_iff
#print axioms QuantumCommon.outer_label_prepare
#print axioms QuantumCommon.outer_levels_closed
#print axioms QuantumCommon.outer_levels_limit
#print axioms QuantumCommon.outer_levels_min
#print axioms QuantumCommon.outer_levels_optimum
#print axioms QuantumCommon.outer_levels_strict
#print axioms QuantumCommon.outer_levels_zero
#print axioms QuantumCommon.outer_mass_bounds
#print axioms QuantumCommon.outer_mass_origin
#print axioms QuantumCommon.outer_mass_words
#print axioms QuantumCommon.outer_measure_prepare
#print axioms QuantumCommon.outer_measure_remainder
#print axioms QuantumCommon.outer_minimum
#print axioms QuantumCommon.outer_mix_formula
#print axioms QuantumCommon.outer_mix_zero
#print axioms QuantumCommon.outer_model_exact
#print axioms QuantumCommon.outer_model_prepare
#print axioms QuantumCommon.outer_model_state
#print axioms QuantumCommon.outer_near_necessary
#print axioms QuantumCommon.outer_near_rule
#print axioms QuantumCommon.outer_near_self
#print axioms QuantumCommon.outer_nested_allocation
#print axioms QuantumCommon.outer_nested_iff
#print axioms QuantumCommon.outer_nested_near
#print axioms QuantumCommon.outer_nested_test
#print axioms QuantumCommon.outer_no_loss
#print axioms QuantumCommon.outer_norm_bound
#print axioms QuantumCommon.outer_optimum
#print axioms QuantumCommon.outer_order_cancel
#print axioms QuantumCommon.outer_order_limit
#print axioms QuantumCommon.outer_orthogonal_square
#print axioms QuantumCommon.outer_pairs_floor
#print axioms QuantumCommon.outer_pairs_iff
#print axioms QuantumCommon.outer_part_fixed
#print axioms QuantumCommon.outer_part_pos
#print axioms QuantumCommon.outer_partition
#print axioms QuantumCommon.outer_partition_cross
#print axioms QuantumCommon.outer_plain_near
#print axioms QuantumCommon.outer_power_approx
#print axioms QuantumCommon.outer_power_disjoint
#print axioms QuantumCommon.outer_power_eventual
#print axioms QuantumCommon.outer_power_floor
#print axioms QuantumCommon.outer_power_interior
#print axioms QuantumCommon.outer_power_limit
#print axioms QuantumCommon.outer_power_limit_rows
#print axioms QuantumCommon.outer_power_mass
#print axioms QuantumCommon.outer_power_projection
#print axioms QuantumCommon.outer_power_rate
#print axioms QuantumCommon.outer_power_ratio
#print axioms QuantumCommon.outer_prepare
#print axioms QuantumCommon.outer_prepare_many
#print axioms QuantumCommon.outer_prepared_state
#print axioms QuantumCommon.outer_projection_deviation
#print axioms QuantumCommon.outer_pure_block
#print axioms QuantumCommon.outer_pure_commute
#print axioms QuantumCommon.outer_pure_equal
#print axioms QuantumCommon.outer_pure_exists
#print axioms QuantumCommon.outer_pure_model
#print axioms QuantumCommon.outer_pure_power
#print axioms QuantumCommon.outer_pure_projection
#print axioms QuantumCommon.outer_pure_target
#print axioms QuantumCommon.outer_rate_maximum
#print axioms QuantumCommon.outer_rate_necessary
#print axioms QuantumCommon.outer_rates
#print axioms QuantumCommon.outer_rates_fixed
#print axioms QuantumCommon.outer_real_trace
#print axioms QuantumCommon.outer_refill
#print axioms QuantumCommon.outer_register_cover
#print axioms QuantumCommon.outer_register_exact
#print axioms QuantumCommon.outer_register_same
#print axioms QuantumCommon.outer_register_state
#print axioms QuantumCommon.outer_residual
#print axioms QuantumCommon.outer_residual_slack
#print axioms QuantumCommon.outer_return_near
#print axioms QuantumCommon.outer_sample_bound
#print axioms QuantumCommon.outer_sample_interior
#print axioms QuantumCommon.outer_sample_model
#print axioms QuantumCommon.outer_sample_proportional
#print axioms QuantumCommon.outer_sample_source
#print axioms QuantumCommon.outer_sample_target
#print axioms QuantumCommon.outer_shape_test
#print axioms QuantumCommon.outer_shared_shape
#print axioms QuantumCommon.outer_slack_iff
#print axioms QuantumCommon.outer_slack_lt_iff
#print axioms QuantumCommon.outer_slice
#print axioms QuantumCommon.outer_slice_equal
#print axioms QuantumCommon.outer_slice_prepare
#print axioms QuantumCommon.outer_source_test
#print axioms QuantumCommon.outer_strict_error_iff
#print axioms QuantumCommon.outer_strict_minimum
#print axioms QuantumCommon.outer_switch
#print axioms QuantumCommon.outer_tagged_allocation
#print axioms QuantumCommon.outer_tagged_prepare
#print axioms QuantumCommon.outer_tagged_test
#print axioms QuantumCommon.outer_tensor_test
#print axioms QuantumCommon.outer_test_iff
#print axioms QuantumCommon.outer_threshold_closed
#print axioms QuantumCommon.outer_trace_cancel
#print axioms QuantumCommon.outer_unit_floor
#print axioms QuantumCommon.outer_words_rows
