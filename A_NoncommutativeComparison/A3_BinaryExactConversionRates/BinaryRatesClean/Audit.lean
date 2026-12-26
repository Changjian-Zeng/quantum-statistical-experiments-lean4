import QuantumCommon
import BaseAudit

#check QuantumCommon.center_subset_iff
#check QuantumCommon.center_entry
#check QuantumCommon.plain_rate_native
#check QuantumCommon.fixed_rate_native
#check QuantumCommon.plain_native_stable
#check QuantumCommon.fixed_native_stable
#check QuantumCommon.activeBlocks
#check QuantumCommon.active_stable
#check QuantumCommon.parity_strict_not_floor
#check QuantumCommon.unrestricted_rate_top
#check QuantumCommon.empty_output_rate_zero
#check QuantumCommon.strict_iff_lower_floors
#check QuantumCommon.strict_iff_lower_floors_of_down
#check QuantumCommon.empty_strict_zero_fails
#check QuantumCommon.floor_to_strict_rate
#check QuantumCommon.strict_upper_eq_of_down
#check QuantumCommon.ofReal_sup_eq_of_upper_eq
#check QuantumCommon.rate_eq_floor_of_down
#check QuantumCommon.rate_eq_floor
#check QuantumCommon.rate_eq_blocks
#check QuantumCommon.subset_rate_native
#check QuantumCommon.plain_rate_forms
#check QuantumCommon.fixed_rate_forms
#check QuantumCommon.subset_rate_forms
#check QuantumCommon.center_rate_forms
#check CatalystCenterPetz.exists_minimalCatalystCentralDecomp
#check CatalystCenterPetz.catalyst_center_rate_decomposition
#check CatalystCenterPetz.EventuallyAchievesRate
#check CatalystCenterPetz.asymptoticRateOf
#check QuantumCommon.exact_reuse
#check QuantumCommon.fixed_stable
#check QuantumCommon.plain_stable
#check QuantumCommon.block_upper_eq
#check QuantumCommon.endpoint_counterexample
#print axioms QuantumCommon.center_subset_iff
#print axioms QuantumCommon.center_entry
#print axioms QuantumCommon.plain_rate_native
#print axioms QuantumCommon.fixed_rate_native
#print axioms QuantumCommon.plain_native_stable
#print axioms QuantumCommon.fixed_native_stable
#print axioms QuantumCommon.activeBlocks
#print axioms QuantumCommon.active_stable
#print axioms QuantumCommon.parity_strict_not_floor
#print axioms QuantumCommon.unrestricted_rate_top
#print axioms QuantumCommon.empty_output_rate_zero
#print axioms QuantumCommon.strict_iff_lower_floors
#print axioms QuantumCommon.strict_iff_lower_floors_of_down
#print axioms QuantumCommon.empty_strict_zero_fails
#print axioms QuantumCommon.floor_to_strict_rate
#print axioms QuantumCommon.strict_upper_eq_of_down
#print axioms QuantumCommon.ofReal_sup_eq_of_upper_eq
#print axioms QuantumCommon.rate_eq_floor_of_down
#print axioms QuantumCommon.rate_eq_floor
#print axioms QuantumCommon.rate_eq_blocks
#print axioms QuantumCommon.subset_rate_native
#print axioms QuantumCommon.plain_rate_forms
#print axioms QuantumCommon.fixed_rate_forms
#print axioms QuantumCommon.subset_rate_forms
#print axioms QuantumCommon.center_rate_forms
#print axioms CatalystCenterPetz.exists_minimalCatalystCentralDecomp
#print axioms CatalystCenterPetz.catalyst_center_rate_decomposition
#print axioms CatalystCenterPetz.EventuallyAchievesRate
#print axioms CatalystCenterPetz.asymptoticRateOf
#print axioms QuantumCommon.exact_reuse
#print axioms QuantumCommon.fixed_stable
#print axioms QuantumCommon.plain_stable
#print axioms QuantumCommon.block_upper_eq
#print axioms QuantumCommon.endpoint_counterexample

#check QuantumCommon.kraus_mem_range
#check QuantumCommon.channel_range_mono
#check QuantumCommon.block_support_tests
#check QuantumCommon.ordinary_positive_iff
#check QuantumCommon.positive_support_tests
#check QuantumCommon.rate_zero_of_failed_test
#check QuantumCommon.crosses_self
#check QuantumCommon.crosses_empty
#check QuantumCommon.no_cross_of_zero
#check QuantumCommon.faithful_common_range
#check QuantumCommon.Coactive
#check QuantumCommon.fixed_chain_range
#check QuantumCommon.fixed_zero_of_chain
#check QuantumCommon.positive_ofReal_sup_iff
#check QuantumCommon.positive_iff_floor
#check QuantumCommon.positive_iff_one
#check QuantumCommon.plain_one_iff
#check QuantumCommon.all_blocks_of_zero_one
#check QuantumCommon.rate_top_of_zero_one
#check QuantumCommon.active_positive_one
#check QuantumCommon.assemble_active
#check QuantumCommon.active_joint_length
#check QuantumCommon.fixed_positive_of_active
#check QuantumCommon.fixed_positive_iff_active
#check QuantumCommon.fixed_positive_joint
#check QuantumCommon.active_support_tests
#check QuantumCommon.fixed_active_tests
#check QuantumCommon.InCommon
#check QuantumCommon.Crosses
#check QuantumCommon.SupportTests
#check QuantumCommon.kraus_inner_sum
#check QuantumCommon.kraus_pair
#check QuantumCommon.pad_input
#check QuantumCommon.joint_length
#check QuantumCommon.wordVec
#check QuantumCommon.tensor_range_mono
#check QuantumCommon.wordVec_mem
#check QuantumCommon.wordVec_dot
#print axioms QuantumCommon.kraus_mem_range
#print axioms QuantumCommon.channel_range_mono
#print axioms QuantumCommon.block_support_tests
#print axioms QuantumCommon.ordinary_positive_iff
#print axioms QuantumCommon.positive_support_tests
#print axioms QuantumCommon.rate_zero_of_failed_test
#print axioms QuantumCommon.crosses_self
#print axioms QuantumCommon.crosses_empty
#print axioms QuantumCommon.no_cross_of_zero
#print axioms QuantumCommon.faithful_common_range
#print axioms QuantumCommon.Coactive
#print axioms QuantumCommon.fixed_chain_range
#print axioms QuantumCommon.fixed_zero_of_chain
#print axioms QuantumCommon.positive_ofReal_sup_iff
#print axioms QuantumCommon.positive_iff_floor
#print axioms QuantumCommon.positive_iff_one
#print axioms QuantumCommon.plain_one_iff
#print axioms QuantumCommon.all_blocks_of_zero_one
#print axioms QuantumCommon.rate_top_of_zero_one
#print axioms QuantumCommon.active_positive_one
#print axioms QuantumCommon.assemble_active
#print axioms QuantumCommon.active_joint_length
#print axioms QuantumCommon.fixed_positive_of_active
#print axioms QuantumCommon.fixed_positive_iff_active
#print axioms QuantumCommon.fixed_positive_joint
#print axioms QuantumCommon.active_support_tests
#print axioms QuantumCommon.fixed_active_tests
#print axioms QuantumCommon.InCommon
#print axioms QuantumCommon.Crosses
#print axioms QuantumCommon.SupportTests
#print axioms QuantumCommon.kraus_inner_sum
#print axioms QuantumCommon.kraus_pair
#print axioms QuantumCommon.pad_input
#print axioms QuantumCommon.joint_length
#print axioms QuantumCommon.wordVec
#print axioms QuantumCommon.tensor_range_mono
#print axioms QuantumCommon.wordVec_mem
#print axioms QuantumCommon.wordVec_dot

#check QuantumCommon.prepare_of_tests
#check QuantumCommon.prepared_iff_tests
#check QuantumCommon.floor_positive_iff_tests
#check QuantumCommon.prepared_span_iff
#check QuantumCommon.rate_positive_iff_tests
#check QuantumCommon.rate_zero_iff_failed_test
#check QuantumCommon.prepared_pad
#check QuantumCommon.binary_select
#check QuantumCommon.stepWord
#check QuantumCommon.step_tensor
#check QuantumCommon.remainder_step
#check QuantumCommon.amplified_step
#check QuantumCommon.amplified_effects
#check QuantumCommon.amplified_identity
#check QuantumCommon.fits_factor
#check QuantumCommon.realized_reindex
#check QuantumCommon.extendRow
#check QuantumCommon.extendRow_mul
#check QuantumCommon.extendRow_fits
#check QuantumCommon.extendRow_sq
#check QuantumCommon.realized_tensor_right
#check QuantumCommon.realized_tensor_left
#check QuantumCommon.FitsRows
#check QuantumCommon.Realized
#check QuantumCommon.RowSpan
#check QuantumCommon.FitsRows.add
#check QuantumCommon.FitsRows.smul
#check QuantumCommon.FitsRows.realized
#check QuantumCommon.Realized.zero
#check QuantumCommon.Realized.add
#check QuantumCommon.Realized.scale
#check QuantumCommon.Realized.psd
#check QuantumCommon.Realized.channel
#check QuantumCommon.extendRow_output
#check QuantumCommon.effect_trace_sum
#check QuantumCommon.weightedBranch
#check QuantumCommon.weightedBranch_sum
#check QuantumCommon.weightedBranch_apply
#check QuantumCommon.merge_cp_branches
#check QuantumCommon.physical_switch
#check QuantumCommon.BinaryEffect
#check QuantumCommon.BinaryEffect.compl
#check QuantumCommon.state_effect
#check QuantumCommon.positive_trace_product
#check QuantumCommon.BinaryEffect.trace_real
#check QuantumCommon.BinaryEffect.prob
#check QuantumCommon.binary_distinguish
#check QuantumCommon.binary_support
#check QuantumCommon.Prepared
#check QuantumCommon.Selectable
#check QuantumCommon.select_one
#check QuantumCommon.select_compl
#check QuantumCommon.select_mul
#check QuantumCommon.select_pow
#check QuantumCommon.candidate_pair
#check QuantumCommon.select_all
#check QuantumCommon.recognize_rows
#check QuantumCommon.repeated_failure_upper
#check QuantumCommon.amplify_gap
#check QuantumCommon.word_effect_of_span
#check QuantumCommon.support_effect
#check QuantumCommon.support_channel
#check QuantumCommon.reserve_rows
#check QuantumCommon.support_channel_iff
#check QuantumCommon.signed_scale
#check QuantumCommon.flatWord
#check QuantumCommon.tensor_flatten
#check QuantumCommon.Realized.mem_rowSpan
#check QuantumCommon.mixed_signed
#check QuantumCommon.rowSpan_polarization
#check QuantumCommon.rowSpan_hermitian_iff
#check QuantumCommon.rowSpan_signed
#check QuantumCommon.adaptive_span
#check QuantumCommon.crosses_empty_empty
#check QuantumCommon.support_rowSpan_explicit
#check QuantumCommon.support_rowSpan
#check QuantumCommon.prefixCovector
#check QuantumCommon.prefixMat
#check QuantumCommon.prefixMat_one
#check QuantumCommon.prefixMat_probe
#check QuantumCommon.prefix_action
#check QuantumCommon.probeRows_iff
#check QuantumCommon.probe_prefix_subset
#check QuantumCommon.prefixLeft
#check QuantumCommon.prefixRight
#check QuantumCommon.crosses_weaken
#check QuantumCommon.crossed_one
#check QuantumCommon.prefix_decreases
#check QuantumCommon.ProbeRows
#check QuantumCommon.fits_probe
#check QuantumCommon.span_of_cross
#check QuantumCommon.covector_in_range
#check QuantumCommon.left_single_expansion
#check QuantumCommon.right_single_expansion
#check QuantumCommon.one_of_orthogonal_pair
#check QuantumCommon.prependReport
#check QuantumCommon.prepend_total
#check QuantumCommon.prepend_output
#check QuantumCommon.report_stages
#check QuantumCommon.prepare_from_reports
#check QuantumCommon.eventual_calibration
#check QuantumCommon.calibPiece
#check QuantumCommon.calib_piece_sum
#check QuantumCommon.calib_piece_pos
#check QuantumCommon.calibration_psd
#check QuantumCommon.reportMix
#check QuantumCommon.calibratedRows
#check QuantumCommon.report_mix_mul
#check QuantumCommon.report_mix_id
#check QuantumCommon.calibration_identity
#check QuantumCommon.calibration_trace
#check QuantumCommon.calib_sum_range
#check QuantumCommon.calibration_range
#check QuantumCommon.calib_inverse_pattern
#check QuantumCommon.calib_report_unit
#check QuantumCommon.calib_report_inv
#check QuantumCommon.calib_inverse_entry
#check QuantumCommon.calib_range_gram
#check QuantumCommon.calib_sqrt_factor
#check QuantumCommon.calib_dominated
#check QuantumCommon.calib_small
#check QuantumCommon.crosses_image
#check QuantumCommon.support_tests_pullback
#check QuantumCommon.prepared_of_injective_case
#check QuantumCommon.reset_trace_sum
#check QuantumCommon.constant_state_channel
#check QuantumCommon.prepared_constant
#check QuantumCommon.rowSpan_preserves_cross
#check QuantumCommon.crosses_word
#check QuantumCommon.rowSpan_exists_iff
#check QuantumCommon.rowSpan_fixed_iff
#check QuantumCommon.rightFactor
#check QuantumCommon.one_of_double_miss
#check QuantumCommon.crosses_singleton
#check QuantumCommon.support_rowSpan_short
#check QuantumCommon.support_rowSpan_twice
#check QuantumCommon.negativeContribution
#check QuantumCommon.compensate_negative
#check QuantumCommon.correctionSum
#check QuantumCommon.finite_row_positive
#check QuantumCommon.finite_calibration
#print axioms QuantumCommon.prepare_of_tests
#print axioms QuantumCommon.prepared_iff_tests
#print axioms QuantumCommon.floor_positive_iff_tests
#print axioms QuantumCommon.prepared_span_iff
#print axioms QuantumCommon.rate_positive_iff_tests
#print axioms QuantumCommon.rate_zero_iff_failed_test
#print axioms QuantumCommon.prepared_pad
#print axioms QuantumCommon.binary_select
#print axioms QuantumCommon.stepWord
#print axioms QuantumCommon.step_tensor
#print axioms QuantumCommon.remainder_step
#print axioms QuantumCommon.amplified_step
#print axioms QuantumCommon.amplified_effects
#print axioms QuantumCommon.amplified_identity
#print axioms QuantumCommon.fits_factor
#print axioms QuantumCommon.realized_reindex
#print axioms QuantumCommon.extendRow
#print axioms QuantumCommon.extendRow_mul
#print axioms QuantumCommon.extendRow_fits
#print axioms QuantumCommon.extendRow_sq
#print axioms QuantumCommon.realized_tensor_right
#print axioms QuantumCommon.realized_tensor_left
#print axioms QuantumCommon.FitsRows
#print axioms QuantumCommon.Realized
#print axioms QuantumCommon.RowSpan
#print axioms QuantumCommon.FitsRows.add
#print axioms QuantumCommon.FitsRows.smul
#print axioms QuantumCommon.FitsRows.realized
#print axioms QuantumCommon.Realized.zero
#print axioms QuantumCommon.Realized.add
#print axioms QuantumCommon.Realized.scale
#print axioms QuantumCommon.Realized.psd
#print axioms QuantumCommon.Realized.channel
#print axioms QuantumCommon.extendRow_output
#print axioms QuantumCommon.effect_trace_sum
#print axioms QuantumCommon.weightedBranch
#print axioms QuantumCommon.weightedBranch_sum
#print axioms QuantumCommon.weightedBranch_apply
#print axioms QuantumCommon.merge_cp_branches
#print axioms QuantumCommon.physical_switch
#print axioms QuantumCommon.BinaryEffect
#print axioms QuantumCommon.BinaryEffect.compl
#print axioms QuantumCommon.state_effect
#print axioms QuantumCommon.positive_trace_product
#print axioms QuantumCommon.BinaryEffect.trace_real
#print axioms QuantumCommon.BinaryEffect.prob
#print axioms QuantumCommon.binary_distinguish
#print axioms QuantumCommon.binary_support
#print axioms QuantumCommon.Prepared
#print axioms QuantumCommon.Selectable
#print axioms QuantumCommon.select_one
#print axioms QuantumCommon.select_compl
#print axioms QuantumCommon.select_mul
#print axioms QuantumCommon.select_pow
#print axioms QuantumCommon.candidate_pair
#print axioms QuantumCommon.select_all
#print axioms QuantumCommon.recognize_rows
#print axioms QuantumCommon.repeated_failure_upper
#print axioms QuantumCommon.amplify_gap
#print axioms QuantumCommon.word_effect_of_span
#print axioms QuantumCommon.support_effect
#print axioms QuantumCommon.support_channel
#print axioms QuantumCommon.reserve_rows
#print axioms QuantumCommon.support_channel_iff
#print axioms QuantumCommon.signed_scale
#print axioms QuantumCommon.flatWord
#print axioms QuantumCommon.tensor_flatten
#print axioms QuantumCommon.Realized.mem_rowSpan
#print axioms QuantumCommon.mixed_signed
#print axioms QuantumCommon.rowSpan_polarization
#print axioms QuantumCommon.rowSpan_hermitian_iff
#print axioms QuantumCommon.rowSpan_signed
#print axioms QuantumCommon.adaptive_span
#print axioms QuantumCommon.crosses_empty_empty
#print axioms QuantumCommon.support_rowSpan_explicit
#print axioms QuantumCommon.support_rowSpan
#print axioms QuantumCommon.prefixCovector
#print axioms QuantumCommon.prefixMat
#print axioms QuantumCommon.prefixMat_one
#print axioms QuantumCommon.prefixMat_probe
#print axioms QuantumCommon.prefix_action
#print axioms QuantumCommon.probeRows_iff
#print axioms QuantumCommon.probe_prefix_subset
#print axioms QuantumCommon.prefixLeft
#print axioms QuantumCommon.prefixRight
#print axioms QuantumCommon.crosses_weaken
#print axioms QuantumCommon.crossed_one
#print axioms QuantumCommon.prefix_decreases
#print axioms QuantumCommon.ProbeRows
#print axioms QuantumCommon.fits_probe
#print axioms QuantumCommon.span_of_cross
#print axioms QuantumCommon.covector_in_range
#print axioms QuantumCommon.left_single_expansion
#print axioms QuantumCommon.right_single_expansion
#print axioms QuantumCommon.one_of_orthogonal_pair
#print axioms QuantumCommon.prependReport
#print axioms QuantumCommon.prepend_total
#print axioms QuantumCommon.prepend_output
#print axioms QuantumCommon.report_stages
#print axioms QuantumCommon.prepare_from_reports
#print axioms QuantumCommon.eventual_calibration
#print axioms QuantumCommon.calibPiece
#print axioms QuantumCommon.calib_piece_sum
#print axioms QuantumCommon.calib_piece_pos
#print axioms QuantumCommon.calibration_psd
#print axioms QuantumCommon.reportMix
#print axioms QuantumCommon.calibratedRows
#print axioms QuantumCommon.report_mix_mul
#print axioms QuantumCommon.report_mix_id
#print axioms QuantumCommon.calibration_identity
#print axioms QuantumCommon.calibration_trace
#print axioms QuantumCommon.calib_sum_range
#print axioms QuantumCommon.calibration_range
#print axioms QuantumCommon.calib_inverse_pattern
#print axioms QuantumCommon.calib_report_unit
#print axioms QuantumCommon.calib_report_inv
#print axioms QuantumCommon.calib_inverse_entry
#print axioms QuantumCommon.calib_range_gram
#print axioms QuantumCommon.calib_sqrt_factor
#print axioms QuantumCommon.calib_dominated
#print axioms QuantumCommon.calib_small
#print axioms QuantumCommon.crosses_image
#print axioms QuantumCommon.support_tests_pullback
#print axioms QuantumCommon.prepared_of_injective_case
#print axioms QuantumCommon.reset_trace_sum
#print axioms QuantumCommon.constant_state_channel
#print axioms QuantumCommon.prepared_constant
#print axioms QuantumCommon.rowSpan_preserves_cross
#print axioms QuantumCommon.crosses_word
#print axioms QuantumCommon.rowSpan_exists_iff
#print axioms QuantumCommon.rowSpan_fixed_iff
#print axioms QuantumCommon.rightFactor
#print axioms QuantumCommon.one_of_double_miss
#print axioms QuantumCommon.crosses_singleton
#print axioms QuantumCommon.support_rowSpan_short
#print axioms QuantumCommon.support_rowSpan_twice
#print axioms QuantumCommon.negativeContribution
#print axioms QuantumCommon.compensate_negative
#print axioms QuantumCommon.correctionSum
#print axioms QuantumCommon.finite_row_positive
#print axioms QuantumCommon.finite_calibration


#check QuantumCommon.strict_window
#check QuantumCommon.binary_rate_bound
#print axioms QuantumCommon.approx_prefix_mass
#print axioms QuantumCommon.approx_mass
#print axioms QuantumCommon.exp_mass
#print axioms QuantumCommon.block_sup_lub
#print axioms QuantumCommon.eventual_sup_eq
#print axioms QuantumCommon.rates_subset_blocks
#print axioms QuantumCommon.eventually_best_gt
#print axioms QuantumCommon.best_tendsto
#print axioms QuantumCommon.betterP
#print axioms QuantumCommon.betterP_pos
#print axioms QuantumCommon.betterP_lt_one
#print axioms QuantumCommon.better_power
#print axioms QuantumCommon.betterZ
#print axioms QuantumCommon.betterZ_psd
#print axioms QuantumCommon.betterZ_trace
#print axioms QuantumCommon.better_leftR
#print axioms QuantumCommon.better_leftS
#print axioms QuantumCommon.binaryRows
#print axioms QuantumCommon.binary_joint_iff
#print axioms QuantumCommon.binary_tensor_rows
#print axioms QuantumCommon.state_iff_faithful
#print axioms QuantumCommon.binary_faithful_iff
#print axioms QuantumCommon.positiveOfCert
#print axioms QuantumCommon.positive_cert
#print axioms QuantumCommon.cert_ptp_rows_iff
#print axioms QuantumCommon.converts_iff_positive
#print axioms QuantumCommon.both_iff_positive
#print axioms QuantumCommon.transfer_mass
#print axioms QuantumCommon.CommonMass
#print axioms QuantumCommon.exact_common_mass
#print axioms QuantumCommon.prefix_common_mass
#print axioms QuantumCommon.schedule_upper
#print axioms QuantumCommon.kraus_channel
#print axioms QuantumCommon.choiOnPairs
#print axioms QuantumCommon.channel_choi_psd
#print axioms QuantumCommon.kraus_of_choi_psd
#print axioms QuantumCommon.channel_iff_kraus
#print axioms QuantumCommon.channel_iff_choi
#print axioms QuantumCommon.linearOfChoi
#print axioms QuantumCommon.choi_of_linearOfChoi
#print axioms QuantumCommon.linearOfChoi_of_choi
#print axioms QuantumCommon.choi_trace_iff
#print axioms QuantumCommon.exact_iff_choi_sdp
#print axioms QuantumCommon.colMass
#print axioms QuantumCommon.colMass_pos
#print axioms QuantumCommon.colMass_sums
#print axioms QuantumCommon.common_compare
#print axioms QuantumCommon.common_root_in_coordinates
#print axioms QuantumCommon.faithful_common_root
#print axioms QuantumCommon.exists_congruence_pair
#print axioms QuantumCommon.prefix_exp_iff
#print axioms QuantumCommon.eventual_exp_prefix_iff
#print axioms QuantumCommon.exp_prefix
#print axioms QuantumCommon.gapSource
#print axioms QuantumCommon.gapTarget
#print axioms QuantumCommon.positiveBlocks
#print axioms QuantumCommon.exactOK_iff_positive
#print axioms QuantumCommon.gap_stable
#print axioms QuantumCommon.positive_mass
#print axioms QuantumCommon.massSlope
#print axioms QuantumCommon.massSlope_pos
#print axioms QuantumCommon.massSlope_strict
#print axioms QuantumCommon.positive_output_bound
#print axioms QuantumCommon.gap_finite
#print axioms QuantumCommon.gap_upper
#print axioms QuantumCommon.gap_floor_upper
#print axioms QuantumCommon.fixed_mass_law
#print axioms QuantumCommon.fixed_strict_gap
#print axioms QuantumCommon.original_decay_strict
#print axioms QuantumCommon.transverse_product_involution
#print axioms QuantumCommon.galke_joint_witness
#print axioms QuantumCommon.anchor_mass_of
#print axioms QuantumCommon.anchor_mass
#print axioms QuantumCommon.anchor_power
#print axioms QuantumCommon.mixed_mass_law
#print axioms QuantumCommon.mixed_strict_gap
#print axioms QuantumCommon.midpoint_mass_law
#print axioms QuantumCommon.midpoint_strict_gap
#print axioms QuantumCommon.midpoint_operational_gap
#print axioms QuantumCommon.anchorZ
#print axioms QuantumCommon.anchorZ_psd
#print axioms QuantumCommon.anchorZ_trace
#print axioms QuantumCommon.anchor_leftR
#print axioms QuantumCommon.anchor_leftS
#print axioms QuantumCommon.traceSlope
#print axioms QuantumCommon.MassLaw
#print axioms QuantumCommon.slope_pos
#print axioms QuantumCommon.slope_lt_inv
#print axioms QuantumCommon.mass_exact_affine
#print axioms QuantumCommon.mass_exact_linear
#print axioms QuantumCommon.mass_rate
#print axioms QuantumCommon.mass_approx_prefix
#print axioms QuantumCommon.mass_approx_rate
#print axioms QuantumCommon.StrictGap
#print axioms QuantumCommon.strict_gap_of_power
#print axioms QuantumCommon.slope_from_mass
#print axioms QuantumCommon.slope_from_prefactor
#print axioms QuantumCommon.slope_from_double
#print axioms QuantumCommon.best_affine_limsup
#print axioms QuantumCommon.overlap_root_limit
#print axioms QuantumCommon.overlap_sharp
#print axioms QuantumCommon.trace_set_mono
#print axioms QuantumCommon.common_sup_mono
#print axioms QuantumCommon.parallel_positive_transport
#print axioms QuantumCommon.parallel_split_bound
#print axioms QuantumCommon.parallel_cp
#print axioms QuantumCommon.parallel_cptp
#print axioms QuantumCommon.parallel_cptp_trace
#print axioms QuantumCommon.parallel_diagonal
#print axioms QuantumCommon.trace_congruence
#print axioms QuantumCommon.parallel_lower
#print axioms QuantumCommon.tensor_form_trace
#print axioms QuantumCommon.tensor_lower_asymmetric
#print axioms QuantumCommon.tensor_lower
#print axioms QuantumCommon.parallel_upper
#print axioms QuantumCommon.parallel_trace_upper
#print axioms QuantumCommon.parallel_common
#print axioms QuantumCommon.commonTraces
#print axioms QuantumCommon.common_trace_sandwich
#print axioms QuantumCommon.parallel_self
#print axioms QuantumCommon.parallel_constant_optimal
#print axioms QuantumCommon.exact_iff_choi_rows
#print axioms QuantumCommon.perfect_iff_plain
#print axioms QuantumCommon.imperfectKraus
#print axioms QuantumCommon.imperfect_iff_kraus
#print axioms QuantumCommon.imperfectKraus_approxOK
#print axioms QuantumCommon.PositiveTP
#print axioms QuantumCommon.PositiveExact
#print axioms QuantumCommon.positive_exact_refl
#print axioms QuantumCommon.positive_exact_trans
#print axioms QuantumCommon.positive_valid
#print axioms QuantumCommon.exact_positive
#print axioms QuantumCommon.unified_ptp_iff
#print axioms QuantumCommon.pressure_deriv
#print axioms QuantumCommon.pressure_support
#print axioms QuantumCommon.pressure_min_interior
#print axioms QuantumCommon.pressure_min
#print axioms QuantumCommon.congruence_equal_iff
#print axioms QuantumCommon.pressure_deficit
#print axioms QuantumCommon.pressure_strict
#print axioms QuantumCommon.maximalMass
#print axioms QuantumCommon.product_overlap_compare
#print axioms QuantumCommon.gap_best_tendsto
#print axioms QuantumCommon.gap_rate_forms
#print axioms QuantumCommon.gap_operational_witness
#print axioms QuantumCommon.gap_limsup_strict
#print axioms QuantumCommon.remove_constant
#print axioms QuantumCommon.exponent_of_sandwich
#print axioms QuantumCommon.root_of_log_limit
#print axioms QuantumCommon.commonRoot
#print axioms QuantumCommon.root_evaluation
#print axioms QuantumCommon.commonRoot_limit
#print axioms QuantumCommon.maximalMass_nonneg
#print axioms QuantumCommon.maximalMass_mono
#print axioms QuantumCommon.binary_stable
#print axioms QuantumCommon.root_block_order
#print axioms QuantumCommon.root_mul_limit
#print axioms QuantumCommon.root_order
#print axioms QuantumCommon.commonRoot_le_one
#print axioms QuantumCommon.commonRoot_lt
#print axioms QuantumCommon.commonRoot_eq_one_iff
#print axioms QuantumCommon.rootRatio
#print axioms QuantumCommon.binary_output_bound
#print axioms QuantumCommon.binary_rate_bound
#print axioms QuantumCommon.sharpM
#print axioms QuantumCommon.sharpM_psd
#print axioms QuantumCommon.sharp_leftR_ge
#print axioms QuantumCommon.sharp_leftS_ge
#print axioms QuantumCommon.sharpM_trace
#print axioms QuantumCommon.sharpRealPair
#print axioms QuantumCommon.extremalD
#print axioms QuantumCommon.extremalM
#print axioms QuantumCommon.extremalM_common
#print axioms QuantumCommon.sharp_right_trace
#print axioms QuantumCommon.sharp_power
#print axioms QuantumCommon.strict_window
#print axioms QuantumCommon.floor_positive_of_injective_faithful
#print axioms QuantumCommon.concrete_floor
#print axioms QuantumCommon.tensor_congruence
#print axioms QuantumCommon.word_exp_log
#print axioms QuantumCommon.word_tilt_identity
#print axioms QuantumCommon.tilt_bounds
#print axioms QuantumCommon.unified_psd_iff
#print axioms QuantumCommon.unified_pd_iff
#print axioms QuantumCommon.unified_density_iff
#print axioms QuantumCommon.unified_faithful_state_iff
#print axioms QuantumCommon.unified_valid_iff
#print axioms QuantumCommon.unified_faithful_iff
#print axioms QuantumCommon.wordWeight
#print axioms QuantumCommon.wordSum
#print axioms QuantumCommon.pressure
#print axioms QuantumCommon.overlap
#print axioms QuantumCommon.word_abs_upper
#print axioms QuantumCommon.word_exp_abs_lower
#print axioms QuantumCommon.word_weight_sum
#print axioms QuantumCommon.word_variance
#print axioms QuantumCommon.recursiveWord
#print axioms QuantumCommon.tpow_word
#print axioms QuantumCommon.positiveReindex
#print axioms QuantumCommon.positive_relabel_iff
#print axioms QuantumCommon.word_positive_iff
#print axioms QuantumCommon.word_exact_iff
#print axioms QCert.galke_witness
#print axioms QCert.dichotomy_witness
#print axioms QCert.both_refutations
#print axioms QCert.channel
#print axioms QCert.perfect
#print axioms QCert.exact_finite
#print axioms QCert.approximate_finite
#print axioms QCert.exp_finite

#check QuantumCommon.joint_rate_window
#check QuantumCommon.positive_common_iff
#check QuantumCommon.faithful_common_root
#check QuantumCommon.shared_rate_upper
#print axioms QuantumCommon.positive_common_iff
#print axioms QuantumCommon.coveredByStable
#print axioms QuantumCommon.covered_upper
#print axioms QuantumCommon.covered_limit
#print axioms QuantumCommon.kept_mass_upper_ptp
#print axioms QuantumCommon.kept_mass_upper
#print axioms QuantumCommon.kept_mass_factor
#print axioms QuantumCommon.kept_root_order
#print axioms QuantumCommon.kept_output_bound
#print axioms QuantumCommon.faithful_kept_output
#print axioms QuantumCommon.relabel_kept_rows
#print axioms QuantumCommon.kept_word_iff
#print axioms QuantumCommon.common_kron_mem
#print axioms QuantumCommon.common_kron_lower
#print axioms QuantumCommon.common_kron_product
#print axioms QuantumCommon.positive_common_trace
#print axioms QuantumCommon.common_kron_posdef
#print axioms QuantumCommon.root_bracket
#print axioms QuantumCommon.root_order_factor
#print axioms QuantumCommon.zero_factor_counterexample
#print axioms QuantumCommon.sharedBlocks
#print axioms QuantumCommon.ordinary_shared
#print axioms QuantumCommon.shared_root_order
#print axioms QuantumCommon.shared_rate_upper
#print axioms QuantumCommon.shared_mass_linear
#print axioms QuantumCommon.shared_strict_gap
#print axioms QuantumCommon.shared_covered
#print axioms QuantumCommon.shared_gap_limit
#print axioms QuantumCommon.maximalMass_le_mean
#print axioms QuantumCommon.maximalMass_bounds
#print axioms QuantumCommon.joint_rate_window
