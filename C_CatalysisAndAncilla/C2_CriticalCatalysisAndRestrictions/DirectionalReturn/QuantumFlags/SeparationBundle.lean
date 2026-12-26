import QuantumFlags.MixedBlocks
import QuantumFlags.RateFloor
import QuantumFlags.CommonSupport

namespace QuantumFlags
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

theorem kept_lengths (n : ℕ) (hn : 178 ≤ n) :
    ExactConvertible (expTensorPow flatSource n) (expTensorPow flatTarget n) :=
  flat_exact sourceIndex (Equiv.refl _) sourceLeft sourceRight (target P) (target Q) n n
    (mixed_equal source_traces.1 source_traces.2 target_states.2.1 target_states.2.2.2
      forward_block wide_gain n hn)

theorem endpoint_lengths (n : ℕ) (hn : 674 ≤ n) :
    ExactConvertible (expTensorPow flatSource n)
      (expTensorPow flatTarget (Nat.floor (29/28 * (n : ℝ)))) := by
  have e : Nat.floor (29/28 * (n : ℝ)) = 29*n/28 := by
    rw [div_mul_eq_mul_div]
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor
    · rw [le_div_iff₀ (by norm_num : (0:ℝ)<28)]
      exact_mod_cast (show 29*n/28 * 28 ≤ 29*n by omega)
    · rw [div_lt_iff₀ (by norm_num : (0:ℝ)<28)]
      exact_mod_cast (show 29*n < (29*n/28+1)*28 by omega)
  rw [e]
  exact flat_exact sourceIndex (Equiv.refl _) sourceLeft sourceRight (target P) (target Q) n _
    (mixed_rate source_traces.1 source_traces.2 target_states.2.1 target_states.2.2.2
      forward_block wide_gain n hn)

/-- A common pair of experiments throughout, including the unrestricted
finite catalyst and the quantification over all pure-component auxiliaries. -/
theorem separation_bundle :
    IsFaithfulExperiment flatSource ∧ IsFaithfulExperiment flatTarget ∧
    flatSource 0 * flatSource 1 ≠ flatSource 1 * flatSource 0 ∧
    flatTarget 0 * flatTarget 1 ≠ flatTarget 1 * flatTarget 0 ∧
    ExactConvertible (expTensorPow flatSource 28) (expTensorPow flatTarget 29) ∧
    ExactConvertible (expTensorPow flatSource 50) (expTensorPow flatTarget 52) ∧
    AchievableExactRate flatSource flatTarget (29/28) ∧
    26 / 25 ≤ asymptoticExactRate flatSource flatTarget ∧
    (∀ n, 178 ≤ n → ExactConvertible (expTensorPow flatSource n) (expTensorPow flatTarget n)) ∧
    IsPairwiseNonOrthogonal (cyclicShiftCatalyst flatSource flatTarget 28) ∧
    CatalyticConvertibleWith flatSource flatTarget (cyclicShiftCatalyst flatSource flatTarget 28) ∧
    CatalyticConvertible flatSource flatTarget ∧
    (∀ c (C : Experiment 2 c), HasPureDecomposition C →
      ¬ CatalyticConvertibleWith flatSource flatTarget C) ∧
    ¬ HasPureReturn (flatSource 0) (flatSource 1) (flatTarget 0) (flatTarget 1) ∧
    (∀ (D : Type) [Fintype D] [DecidableEq D] (U : Matrix (Fin 5 ⊕ D) (Fin 5 ⊕ D) ℂ),
      U.PosSemidef → U.trace = 1 →
      (CFC.abs (U - zeroPad D (flatTarget 0))).trace.re / 2 ≤ 10 * eta →
      ¬ HasPureReturn (flatSource 0) (flatSource 1) U (zeroPad D (flatTarget 1))) := by
  refine ⟨flat_source_faithful, flat_target_faithful, ?_, target_noncommuting,
    short_gain, long_gain, ⟨by norm_num, 674, endpoint_lengths⟩, strict_rate_gain, kept_lengths,
    cycle_separation.2.1, cycle_separation.2.2.1, cycle_separation.2.2.2.1,
    fun _ C => flat_no_pure_catalyst C, flat_no_flag, fun _ _ _ => flat_no_padded⟩
  intro h
  apply source_noncommuting
  ext i j
  obtain ⟨a,rfl⟩ := sourceIndex.surjective i
  obtain ⟨b,rfl⟩ := sourceIndex.surjective j
  have e := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℂ => M a b) h
  rw [Matrix.mul_apply,Matrix.mul_apply, ← sourceIndex.sum_comp, ← sourceIndex.sum_comp]
  exact e

end QuantumFlags
