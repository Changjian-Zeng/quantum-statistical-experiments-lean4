import ArcCoefficients
import ArcCompact
import ArcCompression
import ArcFamily
import ArcMonotone
import ArcPhysical
import ArcRoots
import ArcSpectrum
import ArcSteps
import OrderAdjoint
import OrderContraction
import OrderData
import OrderDrift
import OrderFamily
import OrderPeak
import OrderReflect
import OrderScalar
import OrderSigns
import OrderTests
import OrderWeighted

#print axioms ArcFamily.packet_window
#print axioms ArcFamily.ordinary_compact
#print axioms ArcFamily.Columns
#print axioms ArcFamily.ordinaryImage
#print axioms ArcFamily.image_closed
#print axioms ArcFamily.definite_rep
#print axioms ArcFamily.compressed_definite
#print axioms ArcFamily.compress
#print axioms ArcFamily.compress_nonempty
#print axioms ArcFamily.basis_channels
#print axioms ArcFamily.compress_exact
#print axioms ArcFamily.compress_frame
#print axioms ArcFamily.compress_map
#print axioms ArcFamily.in_joint_closure
#print axioms ArcFamily.Physical.roots
#print axioms ArcFamily.readout
#print axioms ArcFamily.readout_spec
#print axioms ArcFamily.readout_roots
#print axioms ArcFamily.physicalImage
#print axioms ArcFamily.arcImage
#print axioms ArcFamily.arc_image_range
#print axioms ArcFamily.physical_image_closed
#print axioms ArcFamily.physical_in_closure
#print axioms ArcFamily.classification
#print axioms ArcFamily.partition_mass
#print axioms ArcFamily.value
#print axioms ArcFamily.overlap_value
#print axioms ArcFamily.direct_value_eq
#print axioms ArcFamily.read_weight
#print axioms ArcFamily.value_trace
#print axioms ArcFamily.value_compress
#print axioms ArcFamily.value_dpi
#print axioms ArcFamily.Physical
#print axioms ArcFamily.Physical.move
#print axioms ArcFamily.Physical.stretch
#print axioms ArcFamily.Physical.ordinary
#print axioms ArcFamily.value_mul
#print axioms ArcFamily.value_one
#print axioms ArcFamily.value_scalar
#print axioms ArcFamily.value_physical
#print axioms ArcFamily.partitionOf
#print axioms ArcFamily.pair_physical
#print axioms ArcFamily.symmetric
#print axioms ArcFamily.symmetric_continuous
#print axioms ArcFamily.symmetric_coeff
#print axioms ArcFamily.symmetric_reindex
#print axioms ArcFamily.symmetric_pos
#print axioms ArcFamily.ordered_le
#print axioms ArcFamily.ordered_unique
#print axioms ArcFamily.Column
#print axioms ArcFamily.Roots
#print axioms ArcFamily.Roots.coeff
#print axioms ArcFamily.Roots.unique
#print axioms ArcFamily.root_prefix
#print axioms ArcFamily.EigenColumn
#print axioms ArcFamily.eigen_exists
#print axioms ArcFamily.EigenColumn.pos
#print axioms ArcFamily.EigenColumn.prefix
#print axioms ArcFamily.EigenColumn.roots
#print axioms ArcFamily.finite_columns
#print axioms ArcFamily.ordinary_physical
#print axioms ArcFamily.direct_positive
#print axioms ArcFamily.direct_power_positive
#print axioms ArcFamily.ArcColumn
#print axioms ArcFamily.arc_column_iff
#print axioms ArcFamily.simultaneous_roots
#print axioms ArcFamily.phaseData
#print axioms ArcFamily.all_phase_peak
#print axioms ArcFamily.Partition
#print axioms ArcFamily.operator
#print axioms ArcFamily.operator_compatible
#print axioms ArcFamily.operator_trace
#print axioms ArcFamily.finite_phases
#print axioms ArcFamily.finite_phase_peak
#print axioms ArcFamily.marginal_data
#print axioms ArcFamily.simultaneous_steps
#print axioms OrderFamily.inverse_square
#print axioms OrderFamily.relative_trace
#print axioms OrderFamily.adjoint_bound
#print axioms OrderFamily.reflection
#print axioms OrderFamily.reflected_bound
#print axioms OrderFamily.family_return
#print axioms OrderFamily.MaxBound.contract
#print axioms OrderFamily.reflected_step
#print axioms OrderFamily.MaxBound.mirror_order
#print axioms OrderFamily.Upper.ordinary
#print axioms OrderFamily.reverse_each
#print axioms OrderFamily.elevated_dpi
#print axioms OrderFamily.elevated_mul
#print axioms OrderFamily.elevated_unit
#print axioms OrderFamily.elevated_scalar
#print axioms OrderFamily.rowTrace
#print axioms OrderFamily.Tangent
#print axioms OrderFamily.Tangent.scale
#print axioms OrderFamily.Tangent.uniform
#print axioms OrderFamily.Tangent.plus
#print axioms OrderFamily.exp_average
#print axioms OrderFamily.Tangent.sign
#print axioms OrderFamily.elevated_upper
#print axioms OrderFamily.upperTables
#print axioms OrderFamily.lowerTables
#print axioms OrderFamily.upper_simultaneous
#print axioms OrderFamily.upper_comparison
#print axioms OrderFamily.lower_comparison
#print axioms OrderFamily.upper_iff
#print axioms OrderFamily.lower_iff
#print axioms OrderFamily.Reading.reindex
#print axioms OrderFamily.Reading.unit
#print axioms OrderFamily.Reading.tensor
#print axioms OrderFamily.radius
#print axioms OrderFamily.Peak.radius_scale
#print axioms OrderFamily.Peak.top
#print axioms OrderFamily.Peak.ignore
#print axioms OrderFamily.Peak.compressed
#print axioms OrderFamily.mirrorAt
#print axioms OrderFamily.mirror_pos
#print axioms OrderFamily.mirror
#print axioms OrderFamily.mirror_twice
#print axioms OrderFamily.mirror_sum
#print axioms OrderFamily.mirror_prod
#print axioms OrderFamily.mirror_unitary
#print axioms OrderFamily.mirrorLog
#print axioms OrderFamily.mirror_scalar
#print axioms OrderFamily.mirrorCoeff
#print axioms OrderFamily.mirror_weight
#print axioms OrderFamily.mirror_degree
#print axioms OrderFamily.relative
#print axioms OrderFamily.relative_base
#print axioms OrderFamily.Tangent.axis
#print axioms OrderFamily.Tangent.axis_mono
#print axioms OrderFamily.Tangent.scalar
#print axioms OrderFamily.MaxBound
#print axioms OrderFamily.Upper.bound
#print axioms OrderFamily.Peak.bound
#print axioms OrderFamily.anchorFactor
#print axioms OrderFamily.anchorFactor_pos
#print axioms OrderFamily.MaxBound.anchor
#print axioms OrderFamily.MaxBound.strict_background
#print axioms OrderFamily.approach_one
#print axioms OrderFamily.MaxBound.background
#print axioms OrderFamily.Forward
#print axioms OrderFamily.Backward
#print axioms OrderFamily.unitary_step
#print axioms OrderFamily.unitary_value
#print axioms OrderFamily.fold_step
#print axioms OrderFamily.Reading
#print axioms OrderFamily.Lower
#print axioms OrderFamily.Upper
#print axioms OrderFamily.Peak
#print axioms OrderFamily.Reading.scale
#print axioms OrderFamily.Reading.uniform
#print axioms OrderFamily.thick_difference
#print axioms OrderFamily.Lower.ordinary
#print axioms OrderFamily.elevated
#print axioms OrderFamily.elevated_trace
#print axioms OrderFamily.elevated_explicit
#print axioms OrderFamily.mirror_tensor
#print axioms OrderFamily.mirror_link
#print axioms OrderFamily.operator_link
#print axioms OrderFamily.elevated_compress
