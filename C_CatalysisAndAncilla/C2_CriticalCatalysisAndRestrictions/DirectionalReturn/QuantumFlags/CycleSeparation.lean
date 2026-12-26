import QuantumFlags.FiniteSeparation
import QuantumFlags.TraceRadius
import QuantumFlags.FlattenChannel
import QuantumFlags.BlockLengths
import ZeroInterDuality.ZeroInterRateAndCyclicCatalyst

namespace QuantumFlags
open Matrix ZeroInterDuality

theorem short_block (n m : ℕ) (h : m ≤ 29 * (n / 28)) :
    ExactConvertible (expTensorPow flatSource n) (expTensorPow flatTarget m) :=
  flat_exact sourceIndex (Equiv.refl _) sourceLeft sourceRight (target P) (target Q) n m
    (block_yield source_traces.1 source_traces.2 target_states.2.1 target_states.2.2.2
      forward_block n m h)

theorem short_gain :
    ExactConvertible (expTensorPow flatSource 28) (expTensorPow flatTarget 29) :=
  short_block 28 29 (by decide)

theorem eventual_equal (n : ℕ) (hn : 756 ≤ n) :
    ExactConvertible (expTensorPow flatSource n) (expTensorPow flatTarget n) :=
  short_block n n (by omega)

/-- The witness is the finite cyclic catalyst built from these very experiments. -/
theorem cycle_separation :
    IsValidExperiment (cyclicShiftCatalyst flatSource flatTarget 28) ∧
    IsPairwiseNonOrthogonal (cyclicShiftCatalyst flatSource flatTarget 28) ∧
    CatalyticConvertibleWith flatSource flatTarget (cyclicShiftCatalyst flatSource flatTarget 28) ∧
    CatalyticConvertible flatSource flatTarget ∧
    ¬ HasPureReturn sourceLeft sourceRight (target P) (target Q) := by
  obtain ⟨hvalid, hpair, hwith, hcat⟩ := exactBlockConvertible_imp_cyclicShift_catalytic
    flat_source_valid flat_target_valid (show 1 ≤ 28 by decide) (short_block 28 28 (by decide))
  exact ⟨hvalid,hpair,hwith,hcat,no_flag_return⟩

end QuantumFlags
