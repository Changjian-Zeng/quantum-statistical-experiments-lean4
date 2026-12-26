import Lean
import QuantumReversibility.QuantumReversibilityMaster

open Lean

def checkTheoremAxioms (decl : Name) : MetaM Unit := do
  let axs ← collectAxioms decl
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.toList.filter (fun a => !allowed.contains a)
  IO.println s!"{decl} => {axs.toList} (disallowed: {bad})"
  if !bad.isEmpty then
    throwError s!"Disallowed axioms found in {decl}: {bad}"

#eval do
  let targets : List Name := [
    ``QuantumReversibility.master_block_interconversion_rate_lock,
    ``QuantumReversibility.master_global_monotone_roundtrip_lock,
    ``QuantumReversibility.master_global_monotone_roundtrip_lock_catalytic,
    ``QuantumReversibility.master_lieb_ruskai_cptp_inequality,
    ``QuantumReversibility.master_vandermonde_zero_multiplicity_bound,
    ``QuantumReversibility.master_log_partition_variance_and_zero_existence,
    ``QuantumReversibility.master_linear_growth_coeff_vanishing,
    ``QuantumReversibility.master_diff_eq_rational_coprime_bounds,
    ``QuantumReversibility.master_asymptotic_reversibility_three_way_equiv,
    ``QuantumReversibility.master_coprime_dimension_bound_simultaneous_tightness,
    ``QuantumReversibility.master_matrix_involution_properties,
    ``QuantumReversibility.master_reciprocal_order_duality_involution,
    ``QuantumReversibility.master_petz_pullback_instrument,
    ``QuantumReversibility.exactConvertible_coin_pow_to_binomial,
    ``QuantumReversibility.exactConvertible_binomial_to_coin_pow,
    ``QuantumReversibility.reciprocalOrderDualEquiv,
    ``QuantumReversibility.petzPullback_single_block_core,
    ``QuantumReversibility.petzPullback_sum_trace_preserving
  ]
  for t in targets do
    checkTheoremAxioms t
  IO.println "ALL_AXIOM_CHECKS_PASSED = TRUE"
