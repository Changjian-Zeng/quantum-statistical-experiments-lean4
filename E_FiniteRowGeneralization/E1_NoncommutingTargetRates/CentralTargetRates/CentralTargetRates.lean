import CtAccuracy
import CtAtoms
import CtBlocks
import CtBundle
import CtConsequences
import CtControl
import CtFinish
import CtFinishBlocks
import CtFinishRows
import CtFlow
import CtInstrument
import CtLift
import CtMartAverage
import CtMartBase
import CtMartBounds
import CtMartCorrect
import CtMartError
import CtMartKernel
import CtMartLimit
import CtMartLimitCost
import CtMartLimitSlope
import CtMartMain
import CtMartMatch
import CtMartPick
import CtMartPrep
import CtMartRare
import CtMartReports
import CtMartRoute
import CtMartSample
import CtMartSolve
import CtMartSwap
import CtMartTail
import CtMartTranslate
import CtMixTotal
import CtPositive
import CtRates
import CtRead
import CtReset
import CtResetActive
import CtResetChannel
import CtResetData
import CtResetLaw
import CtResetLimit
import CtResetMix
import CtResetNormalize
import CtResetOrder
import CtResetProduct
import CtResetRestore
import CtResetSlots
import CtResetSupport
import CtResetTensor
import CtResetWeights
import CtResetWord
import CtRoutes
import CtSelect
import CtSplit
import CtStage
import CtStageMix
import CtTrimBackup
import CtTrimBranch
import CtTrimColumn
import CtTrimControl
import CtTrimCost
import CtTrimError
import CtTrimFinal
import CtTrimGroups
import CtTrimInstrument
import CtTrimPolar
import CtTrimReady
import CtTrimSide
import CtTrimStage
import CtTrimSupply
import CtTrimSupport
import CtTrimTags
import CtWords

#print axioms CentralTargetRates.trace_total
#print axioms CentralTargetRates.state_op
#print axioms CentralTargetRates.flag_accuracy
#print axioms CentralTargetRates.Central
#print axioms CentralTargetRates.fixes_range
#print axioms CentralTargetRates.commute_projection
#print axioms CentralTargetRates.atoms_finite
#print axioms CentralTargetRates.central_blocks
#print axioms CentralTargetRates.gather_weighted
#print axioms CentralTargetRates.gather_label
#print axioms CentralTargetRates.gather_routed
#print axioms CentralTargetRates.ordinary_le_free
#print axioms CentralTargetRates.eventual_below
#print axioms CentralTargetRates.strict_equal_cyclic
#print axioms CentralTargetRates.noisy_blocks
#print axioms CentralTargetRates.flag_projection
#print axioms CentralTargetRates.flag_channel
#print axioms CentralTargetRates.central_target_rate
#print axioms CentralTargetRates.EffBlock
#print axioms CentralTargetRates.amortized_slope
#print axioms CentralTargetRates.eff_lower
#print axioms CentralTargetRates.rate_of_blocks
#print axioms CentralTargetRates.rate_restrict
#print axioms CentralTargetRates.free_restrict
#print axioms CentralTargetRates.central_rate_eq_free
#print axioms CentralTargetRates.word_flow
#print axioms CentralTargetRates.back_one
#print axioms CentralTargetRates.back_sum
#print axioms CentralTargetRates.chain_cp
#print axioms CentralTargetRates.chain_tp
#print axioms CentralTargetRates.instrument_exact
#print axioms CentralTargetRates.channel_branches
#print axioms CentralTargetRates.left_sum
#print axioms CentralTargetRates.right_sum
#print axioms CentralTargetRates.instrument_tensor
#print axioms CentralTargetRates.report_average
#print axioms CentralTargetRates.report_floor
#print axioms CentralTargetRates.report_tail_bound
#print axioms CentralTargetRates.offset_linear
#print axioms CentralTargetRates.offset_spare
#print axioms CentralTargetRates.offset_total
#print axioms CentralTargetRates.avg_bound
#print axioms CentralTargetRates.offset_bound
#print axioms CentralTargetRates.other_route
#print axioms CentralTargetRates.other_baseline
#print axioms CentralTargetRates.baseline_bound
#print axioms CentralTargetRates.slot_probability
#print axioms CentralTargetRates.slot_exact
#print axioms CentralTargetRates.other_equation
#print axioms CentralTargetRates.offset_effect
#print axioms CentralTargetRates.correct_word_mass
#print axioms CentralTargetRates.other_linear
#print axioms CentralTargetRates.other_total
#print axioms CentralTargetRates.route_bound
#print axioms CentralTargetRates.other_bound
#print axioms CentralTargetRates.flat_total
#print axioms CentralTargetRates.slot_linear
#print axioms CentralTargetRates.slot_mass_add
#print axioms CentralTargetRates.slot_total
#print axioms CentralTargetRates.slot_signed_fiber
#print axioms CentralTargetRates.slot_diagonal
#print axioms CentralTargetRates.slot_baseline
#print axioms CentralTargetRates.stage_decay
#print axioms CentralTargetRates.stage_room
#print axioms CentralTargetRates.martingale_parameters
#print axioms CentralTargetRates.scaling_room
#print axioms CentralTargetRates.scaling_cost
#print axioms CentralTargetRates.exp_rate_pow
#print axioms CentralTargetRates.short_choose
#print axioms CentralTargetRates.stage_lengths
#print axioms CentralTargetRates.correct_picks
#print axioms CentralTargetRates.mask_product
#print axioms CentralTargetRates.mask_pick_law
#print axioms CentralTargetRates.matched_pick
#print axioms CentralTargetRates.MainWord
#print axioms CentralTargetRates.IsPick
#print axioms CentralTargetRates.pick_exists
#print axioms CentralTargetRates.fixed_sample
#print axioms CentralTargetRates.product_sample
#print axioms CentralTargetRates.prep_condition
#print axioms CentralTargetRates.prep_failure
#print axioms CentralTargetRates.tail_main_bound
#print axioms CentralTargetRates.IsFrequent
#print axioms CentralTargetRates.frequent_exists
#print axioms CentralTargetRates.frequent_illegal
#print axioms CentralTargetRates.frequent_mass
#print axioms CentralTargetRates.correct_reports
#print axioms CentralTargetRates.cut_positions
#print axioms CentralTargetRates.cut_density
#print axioms CentralTargetRates.pick_route
#print axioms CentralTargetRates.pick_letters
#print axioms CentralTargetRates.scaled_route
#print axioms CentralTargetRates.law_join
#print axioms CentralTargetRates.pick_density
#print axioms CentralTargetRates.adaptive_sample
#print axioms CentralTargetRates.pick_bound
#print axioms CentralTargetRates.scale_div_bound
#print axioms CentralTargetRates.scale_div_restore
#print axioms CentralTargetRates.solve_estimate
#print axioms CentralTargetRates.solve_centered
#print axioms CentralTargetRates.patch_swap
#print axioms CentralTargetRates.density_swap
#print axioms CentralTargetRates.average_pair
#print axioms CentralTargetRates.average_exchange
#print axioms CentralTargetRates.cut_cancellation
#print axioms CentralTargetRates.mask_weight
#print axioms CentralTargetRates.rare_bound
#print axioms CentralTargetRates.main_failure
#print axioms CentralTargetRates.report_shrink
#print axioms CentralTargetRates.report_margin
#print axioms CentralTargetRates.report_diag
#print axioms CentralTargetRates.report_scale
#print axioms CentralTargetRates.report_decomp
#print axioms CentralTargetRates.report_any
#print axioms CentralTargetRates.report_form
#print axioms CentralTargetRates.mix_total
#print axioms CentralTargetRates.prep_lower
#print axioms CentralTargetRates.range_slots
#print axioms CentralTargetRates.central_prepared
#print axioms CentralTargetRates.central_positive_iff
#print axioms CentralTargetRates.central_reserve
#print axioms CentralTargetRates.central_target_strict
#print axioms CentralTargetRates.Slots
#print axioms CentralTargetRates.slots_exist
#print axioms CentralTargetRates.slot_positive
#print axioms CentralTargetRates.slot_range
#print axioms CentralTargetRates.slot_state
#print axioms CentralTargetRates.slot_channel
#print axioms CentralTargetRates.word_absorption
#print axioms CentralTargetRates.word_threshold
#print axioms CentralTargetRates.source_word_absorption
#print axioms CentralTargetRates.live_prior
#print axioms CentralTargetRates.live_total
#print axioms CentralTargetRates.live_prob
#print axioms CentralTargetRates.inactive_total
#print axioms CentralTargetRates.reset_control
#print axioms CentralTargetRates.reset_sum
#print axioms CentralTargetRates.residual_preparation
#print axioms CentralTargetRates.reset_absorption
#print axioms CentralTargetRates.SlotPrep
#print axioms CentralTargetRates.tensor_mixture
#print axioms CentralTargetRates.noisy_words
#print axioms CentralTargetRates.target_words
#print axioms CentralTargetRates.invertible_report
#print axioms CentralTargetRates.weighted_residual_bound
#print axioms CentralTargetRates.reset_state
#print axioms CentralTargetRates.slot_approx_zero
#print axioms CentralTargetRates.slot_approx_close
#print axioms CentralTargetRates.slot_approx_sum
#print axioms CentralTargetRates.noisy_cut
#print axioms CentralTargetRates.noisy_trace
#print axioms CentralTargetRates.noisy_sum
#print axioms CentralTargetRates.noisy_pos
#print axioms CentralTargetRates.noisy_lower
#print axioms CentralTargetRates.conditional_state
#print axioms CentralTargetRates.normalize_positive
#print axioms CentralTargetRates.normalize_word
#print axioms CentralTargetRates.supported_upper
#print axioms CentralTargetRates.relative_positive
#print axioms CentralTargetRates.channel_supported_upper
#print axioms CentralTargetRates.channel_supported_norm
#print axioms CentralTargetRates.channel_supported
#print axioms CentralTargetRates.residual_channel
#print axioms CentralTargetRates.depol_tensor
#print axioms CentralTargetRates.restore_words
#print axioms CentralTargetRates.assemble_slots
#print axioms CentralTargetRates.prepare_slots
#print axioms CentralTargetRates.depol_state
#print axioms CentralTargetRates.weighted_state
#print axioms CentralTargetRates.positive_scale_range
#print axioms CentralTargetRates.depol_range
#print axioms CentralTargetRates.slot_support
#print axioms CentralTargetRates.slot_tensor_succ
#print axioms CentralTargetRates.slot_tensor_mul
#print axioms CentralTargetRates.slot_tensor_star
#print axioms CentralTargetRates.slot_tensor_scale
#print axioms CentralTargetRates.slot_tensor_trace
#print axioms CentralTargetRates.slot_tensor_state
#print axioms CentralTargetRates.slot_depol_comp
#print axioms CentralTargetRates.white_faithful
#print axioms CentralTargetRates.dim_trace
#print axioms CentralTargetRates.dim_pos
#print axioms CentralTargetRates.block_positive
#print axioms CentralTargetRates.slot_white
#print axioms CentralTargetRates.slot_dims
#print axioms CentralTargetRates.slot_prior
#print axioms CentralTargetRates.active_floor
#print axioms CentralTargetRates.local_fix
#print axioms CentralTargetRates.normalized_projection
#print axioms CentralTargetRates.depol_word
#print axioms CentralTargetRates.reset_supported
#print axioms CentralTargetRates.routed_mass
#print axioms CentralTargetRates.select_exact
#print axioms CentralTargetRates.select_cut
#print axioms CentralTargetRates.split_paths
#print axioms CentralTargetRates.Stage
#print axioms CentralTargetRates.stage_mix
#print axioms CentralTargetRates.trim_prepare
#print axioms CentralTargetRates.trim_tag_mem
#print axioms CentralTargetRates.trim_tag_zero
#print axioms CentralTargetRates.trim_backup
#print axioms CentralTargetRates.trim_precompose
#print axioms CentralTargetRates.trim_complement
#print axioms CentralTargetRates.trim_effect_delta
#print axioms CentralTargetRates.trim_branch
#print axioms CentralTargetRates.column_gram
#print axioms CentralTargetRates.branch_positive
#print axioms CentralTargetRates.column_limit
#print axioms CentralTargetRates.column_square
#print axioms CentralTargetRates.column_on_space
#print axioms CentralTargetRates.projection_positive
#print axioms CentralTargetRates.trim_row_bound
#print axioms CentralTargetRates.trim_column_bound
#print axioms CentralTargetRates.trim_column_kills
#print axioms CentralTargetRates.trim_label_trace
#print axioms CentralTargetRates.trim_tag_positive
#print axioms CentralTargetRates.trim_tag_trace
#print axioms CentralTargetRates.trim_tag_size
#print axioms CentralTargetRates.trim_tag_main_trace
#print axioms CentralTargetRates.trim_tag_bound
#print axioms CentralTargetRates.SplitCost
#print axioms CentralTargetRates.split_sum
#print axioms CentralTargetRates.split_add
#print axioms CentralTargetRates.split_mono
#print axioms CentralTargetRates.split_scale
#print axioms CentralTargetRates.split_scale_back
#print axioms CentralTargetRates.split_trace_bound
#print axioms CentralTargetRates.trim_sandwich_trace
#print axioms CentralTargetRates.trim_tag_cost
#print axioms CentralTargetRates.trim_scale_split
#print axioms CentralTargetRates.trim_scale_cost
#print axioms CentralTargetRates.trim_trace_sum
#print axioms CentralTargetRates.trim_instrument_cost
#print axioms CentralTargetRates.trim_parallel
#print axioms CentralTargetRates.report_block
#print axioms CentralTargetRates.report_states
#print axioms CentralTargetRates.close_blocks
#print axioms CentralTargetRates.trim_distance_order
#print axioms CentralTargetRates.trim_remainder
#print axioms CentralTargetRates.trim_group_cost
#print axioms CentralTargetRates.trim_groups
#print axioms CentralTargetRates.trim_residual_fixed
#print axioms CentralTargetRates.trim_instrument_join
#print axioms CentralTargetRates.trim_instrument
#print axioms CentralTargetRates.trim_square_sum
#print axioms CentralTargetRates.trim_square_sub
#print axioms CentralTargetRates.trim_branch_tr
#print axioms CentralTargetRates.trim_polar_bound
#print axioms CentralTargetRates.trim_ready_for
#print axioms CentralTargetRates.trim_ready
#print axioms CentralTargetRates.trim_weight
#print axioms CentralTargetRates.trim_swap
#print axioms CentralTargetRates.trim_aux
#print axioms CentralTargetRates.trim_side
#print axioms CentralTargetRates.trim_stage_word
#print axioms CentralTargetRates.trim_stage_rare
#print axioms CentralTargetRates.trim_stage_fix
#print axioms CentralTargetRates.make_stage
#print axioms CentralTargetRates.trim_gather
#print axioms CentralTargetRates.trim_collect
#print axioms CentralTargetRates.trim_scale
#print axioms CentralTargetRates.trim_extend
#print axioms CentralTargetRates.trim_complete
#print axioms CentralTargetRates.trim_projection_channel
#print axioms CentralTargetRates.trim_slot_states
#print axioms CentralTargetRates.TrimClose
#print axioms CentralTargetRates.trim_close
#print axioms CentralTargetRates.split_post
#print axioms CentralTargetRates.trim_post_close
#print axioms CentralTargetRates.by_tag_sum
#print axioms CentralTargetRates.trim_tagged
#print axioms CentralTargetRates.trim_pair_tags
#print axioms CentralTargetRates.trim_tag_supply
#print axioms CentralTargetRates.sum_tensor
#print axioms CentralTargetRates.slot_resolution
#print axioms CentralTargetRates.slot_projection
#print axioms CentralTargetRates.slot_condition
#print axioms CentralTargetRates.read_words
#print axioms CentralTargetRates.read_keep
