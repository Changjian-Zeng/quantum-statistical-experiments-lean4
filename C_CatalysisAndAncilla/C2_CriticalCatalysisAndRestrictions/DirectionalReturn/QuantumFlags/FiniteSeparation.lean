import QuantumFlags.ForwardBlock
import QuantumFlags.PureExclusion
import QuantumFlags.FlagEquivalence
import QuantumFlags.RayOverlap

namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder

theorem no_flag_return :
    ¬ HasPureReturn sourceLeft sourceRight (target P) (target Q) := by
  rintro ⟨J, H, _, _, _, _, a, b, x, y, hf, R, _, K, tp, ret⟩
  exact no_pure_exact a b x y hf K tp ret

theorem no_classical_auxiliary :
    ¬ HasClassicalReturn sourceLeft sourceRight (target P) (target Q) :=
  fun h => no_flag_return (classical_to_pure _ _ _ _ h)

/-- One fixed pair of experiments realizes both conclusions. -/
theorem finite_separation :
    Fintype.card SourceSpace = 10 ∧ Fintype.card (Fin 5) = 5 ∧
    sourceLeft.PosDef ∧ sourceRight.PosDef ∧
    sourceLeft.trace = 1 ∧ sourceRight.trace = 1 ∧
    sourceLeft * sourceRight ≠ sourceRight * sourceLeft ∧
    (target P).PosDef ∧ (target Q).PosDef ∧
    (target P).trace = 1 ∧ (target Q).trace = 1 ∧
    target P * target Q ≠ target Q * target P ∧
    CommonChannel (wordMatrix 28 sourceLeft) (wordMatrix 28 sourceRight)
      (wordMatrix 29 (target P)) (wordMatrix 29 (target Q)) ∧
    ¬ HasPureReturn sourceLeft sourceRight (target P) (target Q) :=
  ⟨source_dimension, Fintype.card_fin _, source_positive.1, source_positive.2,
    source_traces.1, source_traces.2, source_noncommuting,
    target_states.1, target_states.2.2.1, target_states.2.1, target_states.2.2.2,
    target_noncommuting, forward_block, no_flag_return⟩

end QuantumFlags
