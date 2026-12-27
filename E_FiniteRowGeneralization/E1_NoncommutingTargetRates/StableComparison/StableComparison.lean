import MixtureScale.Base
import MixtureScale.Comparison
import MixtureScale.Continuity
import MixtureScale.Exponential
import MixtureScale.Flat
import MixtureScale.Observations
import MixtureScale.Range
import MixtureScale.Representation
import MixtureScale.Utility
import PacketBlend
import PacketCancellation
import PacketExchange
import PacketExtend
import PacketLayer
import PacketMixture
import PacketSeparation
import PacketStates
import PacketSystems
import PacketTotal
import PacketValues
import PacketWeights
import RowCuts
import RowMonotone
import RowScale
import ScaleBlocks
import ScaleCriterion
import ScalePhysical
import ScaleRate
import ScaleRestriction
import SpectralGauge
import SpectralMaximum
import SpectralOrder
import SpectralSupport

#print axioms MixtureScale.I
#print axioms MixtureScale.J
#print axioms MixtureScale.MidOrder
#print axioms MixtureScale.Flat
#print axioms MixtureScale.Laws
#print axioms MixtureScale.prob_half
#print axioms MixtureScale.prob_mid
#print axioms MixtureScale.prob_sub
#print axioms MixtureScale.prob_mix
#print axioms MixtureScale.Laws.natural
#print axioms MixtureScale.Laws.mono_fst
#print axioms MixtureScale.Laws.gains
#print axioms MixtureScale.Laws.curve_mono
#print axioms MixtureScale.Laws.curve_flat
#print axioms MixtureScale.Laws.curve_mid
#print axioms MixtureScale.almost_edge
#print axioms MixtureScale.right_edge
#print axioms MixtureScale.left_edge
#print axioms MixtureScale.continuous
#print axioms MixtureScale.real_linear
#print axioms MixtureScale.exponential
#print axioms MixtureScale.flat_segment
#print axioms MixtureScale.flat_cases
#print axioms MixtureScale.Readings
#print axioms MixtureScale.obs_mono
#print axioms MixtureScale.obs_congr
#print axioms MixtureScale.readings
#print axioms MixtureScale.MinRule
#print axioms MixtureScale.MaxRule
#print axioms MixtureScale.FullScale
#print axioms MixtureScale.closed_prob
#print axioms MixtureScale.open_sub
#print axioms MixtureScale.Laws.covers
#print axioms MixtureScale.Laws.larger
#print axioms MixtureScale.Laws.triple
#print axioms MixtureScale.Laws.interior
#print axioms MixtureScale.Laws.full
#print axioms MixtureScale.Laws.minimum
#print axioms MixtureScale.Laws.maximum
#print axioms MixtureScale.Laws.cases_scale
#print axioms MixtureScale.LinearRule
#print axioms MixtureScale.ExpRule
#print axioms MixtureScale.affine_shift
#print axioms MixtureScale.linear_or_exp
#print axioms MixtureScale.representation
#print axioms MixtureScale.utility
#print axioms PacketSystems.Scale
#print axioms PacketSystems.Scale.lift
#print axioms PacketSystems.rational_inside
#print axioms PacketSystems.scale_separate
#print axioms PacketSystems.States
#print axioms PacketSystems.mass
#print axioms PacketSystems.pair
#print axioms PacketSystems.pureUnit
#print axioms PacketSystems.many
#print axioms PacketSystems.mass_many
#print axioms PacketSystems.states_faithful
#print axioms PacketSystems.states_valid
#print axioms PacketSystems.mass_floor
#print axioms PacketSystems.mass_cover
#print axioms PacketSystems.Stable
#print axioms PacketSystems.Stable.congr
#print axioms PacketSystems.Stable.many_value
#print axioms RowCompare.Breach
#print axioms RowCompare.Cuts
#print axioms RowCompare.cut_union
#print axioms RowCompare.cut_intersect
#print axioms RowCompare.total_cut
#print axioms RowCompare.sector_mono
#print axioms RowCompare.sector_add
#print axioms RowCompare.mix_bound
#print axioms RowCompare.mix_mono
#print axioms RowCompare.mix_equal
#print axioms RowCompare.strict_direction
#print axioms RowCompare.direction
#print axioms RowCompare.Direction
#print axioms RowCompare.Sector
#print axioms RowCompare.sector_eq
#print axioms RowCompare.neutral
#print axioms RowCompare.sample
#print axioms RowCompare.combine
#print axioms RowCompare.repeatSector
#print axioms RowCompare.sectorMonoid
#print axioms RowCompare.sectorOrder
#print axioms RowCompare.sectorMono
#print axioms RowCompare.sector_zero
#print axioms RowCompare.universal
#print axioms RowCompare.sector_height
#print axioms RowCompare.sector_test
#print axioms PacketSystems.ratios
#print axioms PacketSystems.power_order_iff
#print axioms PacketSystems.Stable.block
#print axioms PacketSystems.scale_read
#print axioms PacketSystems.cancel_repeat
#print axioms PacketSystems.catalyst_blocks
#print axioms PacketSystems.Stable.slope_bound
#print axioms PacketSystems.Stable.upper
#print axioms PacketSystems.bound_positive
#print axioms PacketSystems.bound_cancel
#print axioms PacketSystems.stable_witness
#print axioms PacketSystems.stable_upper_iff
#print axioms PacketSystems.stable_threshold
#print axioms PacketSystems.stable_strict
#print axioms PacketSystems.Weak
#print axioms PacketSystems.Strong
#print axioms PacketSystems.value
#print axioms PacketSystems.value_eq
#print axioms PacketSystems.weak_criterion
#print axioms PacketSystems.strong_criterion
#print axioms PacketSystems.realize
#print axioms PacketSystems.physical_criteria
#print axioms PacketSystems.rate
#print axioms PacketSystems.tested
#print axioms PacketSystems.rate_blocks
#print axioms PacketSystems.rate_upper
#print axioms PacketSystems.Stable.rate_bound
#print axioms PacketSystems.incompatible_rate
#print axioms PacketSystems.finite_rate_minimum
#print axioms PacketSystems.rate_formula
#print axioms PacketSystems.finite_threshold
#print axioms PacketSystems.finite_strict
#print axioms PacketSystems.selectInput
#print axioms PacketSystems.select
#print axioms PacketSystems.select_prior
#print axioms PacketSystems.selectSystem
#print axioms PacketSystems.select_sum
#print axioms PacketSystems.select_prod
#print axioms PacketSystems.stable_pull
#print axioms PacketSystems.Respects
#print axioms PacketSystems.respect_of_block
#print axioms PacketSystems.select_ratios
#print axioms PacketSystems.upper_iff_finite
#print axioms ListSpectrum.Gauge
#print axioms ListSpectrum.translate
#print axioms ListSpectrum.Gauge.at_zero
#print axioms ListSpectrum.Gauge.difference
#print axioms ListSpectrum.Gauge.translated_le
#print axioms ListSpectrum.Gauge.translated_small
#print axioms ListSpectrum.Gauge.translated
#print axioms ListSpectrum.Gauge.translated_touch
#print axioms ListSpectrum.Gauge.preserve
#print axioms ListSpectrum.attain
#print axioms ListSpectrum.maximum
#print axioms ListSpectrum.unit_test
#print axioms ListSpectrum.scaleSet
#print axioms ListSpectrum.height
#print axioms ListSpectrum.Universal
#print axioms ListSpectrum.Tests
#print axioms ListSpectrum.envelope
#print axioms ListSpectrum.scale_nonneg
#print axioms ListSpectrum.scale_bounded
#print axioms ListSpectrum.height_le
#print axioms ListSpectrum.scale_nonempty
#print axioms ListSpectrum.height_pos
#print axioms ListSpectrum.test_le
#print axioms ListSpectrum.height_sub
#print axioms ListSpectrum.height_scale
#print axioms ListSpectrum.height_gauge
#print axioms ListSpectrum.tangentAt
#print axioms ListSpectrum.tangent_chain
#print axioms ListSpectrum.support
#print axioms RowCompare.Compatible
#print axioms RowCompare.cancel
#print axioms RowCompare.cancel_base
#print axioms RowCompare.cancel_law
#print axioms RowCompare.compare_total
#print axioms RowCompare.order_product
#print axioms RowCompare.order_power
#print axioms RowCompare.order_index
#print axioms RowCompare.order_strict
#print axioms RowCompare.Products
#print axioms RowCompare.Span
#print axioms RowCompare.multiply_step
#print axioms RowCompare.difference
#print axioms RowCompare.exchange
#print axioms RowCompare.reverse
#print axioms RowCompare.Piece
#print axioms RowCompare.piece_mix
#print axioms RowCompare.piece_mul
#print axioms RowCompare.Law
#print axioms RowCompare.sum_order
#print axioms RowCompare.extend
#print axioms RowCompare.extend_base
#print axioms RowCompare.extend_pair
#print axioms RowCompare.extend_trans
#print axioms RowCompare.extend_offset
#print axioms RowCompare.extend_scale
#print axioms RowCompare.extend_law
#print axioms RowCompare.intersect
#print axioms PacketSystems.sys_mul_comm
#print axioms PacketSystems.sys_mul_one
#print axioms PacketSystems.sys_distrib
#print axioms PacketSystems.sysProducts
#print axioms PacketSystems.reaches_law
#print axioms PacketSystems.power
#print axioms PacketSystems.state_power
#print axioms PacketSystems.cancel_faithful
#print axioms PacketSystems.faithful_cancel
#print axioms RowCompare.Orders
#print axioms RowCompare.upward
#print axioms RowCompare.total
#print axioms PacketSystems.Input
#print axioms PacketSystems.atom
#print axioms PacketSystems.stack
#print axioms PacketSystems.join
#print axioms PacketSystems.prior
#print axioms PacketSystems.prior_refl
#print axioms PacketSystems.prior_trans
#print axioms PacketSystems.prior_sum
#print axioms PacketSystems.prior_prod
#print axioms PacketSystems.same
#print axioms PacketSystems.System
#print axioms PacketSystems.state
#print axioms PacketSystems.state_surj
#print axioms PacketSystems.state_eq
#print axioms PacketSystems.reaches
#print axioms PacketSystems.reaches_state
#print axioms PacketSystems.sysOne
#print axioms PacketSystems.sysSum
#print axioms PacketSystems.sysProd
#print axioms PacketSystems.state_stack
#print axioms PacketSystems.state_join
#print axioms PacketSystems.state_atom
#print axioms PacketSystems.relabel_eq
#print axioms PacketSystems.flagged
#print axioms PacketSystems.blend
#print axioms PacketSystems.mass_blend
#print axioms PacketSystems.layer
#print axioms PacketSystems.layer_blend
#print axioms PacketSystems.layer_pair
#print axioms PacketSystems.PeakRule
#print axioms PacketSystems.AffineRule
#print axioms PacketSystems.blend_recover
#print axioms RowCompare.Layer
#print axioms RowCompare.plus
#print axioms RowCompare.times
#print axioms RowCompare.layerBase
#print axioms RowCompare.layerId
#print axioms RowCompare.layerAdd
#print axioms RowCompare.layerMul
#print axioms RowCompare.layer_left
#print axioms RowCompare.layer_comm
#print axioms RowCompare.layerRing
#print axioms RowCompare.layer_times
#print axioms RowCompare.layer_plus
#print axioms PacketSystems.layer_same
#print axioms PacketSystems.layer_symm
#print axioms PacketSystems.layer_segment
#print axioms PacketSystems.blend_mono
#print axioms PacketSystems.layer_eq
#print axioms PacketSystems.stable_readings
#print axioms PacketSystems.blend_positive
#print axioms PacketSystems.trichotomy
#print axioms PacketSystems.weight
#print axioms PacketSystems.fixed_matrix_change
#print axioms PacketSystems.flag_trace
#print axioms PacketSystems.weight_trace
#print axioms PacketSystems.scalar_sum
#print axioms PacketSystems.scalar_mul
#print axioms PacketSystems.coef
#print axioms PacketSystems.coef_zero
#print axioms PacketSystems.weight_one
#print axioms PacketSystems.coef_one
#print axioms PacketSystems.coef_add
#print axioms PacketSystems.coef_mul
