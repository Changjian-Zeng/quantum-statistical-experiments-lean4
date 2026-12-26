import QuantumCommon.Classical
import QuantumCommon.ColumnCheck

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

/-- Three normalized pure qubit states. For each fixed achievable classical
target one may choose its own encoder with classical labels only. Returning
the quantum states themselves requires a two-dimensional quantum register.
This does not interchange the task and encoder quantifiers. -/
theorem fixed_classical_vs_quantum :
    (∀ i, IsQuantumState (checkState i)) ∧
    (∀ (d : ℕ) (_ : NeZero d) (y : Fin 3 → Fin d → ℂ),
      Exact checkState (fun i => diagonal (y i)) →
        ViaMemory 1 checkState (fun i => diagonal (y i))) ∧
    (∀ k, ViaMemory k checkState checkState ↔ 2 ≤ k) ∧
    (∀ k, 1 ≤ k → (StateGram k checkState checkState ↔ 2 ≤ k)) := by
  refine ⟨check_states, ?_, check_memory_exact, ?_⟩
  · intro d hd y h
    let _ := hd
    exact (classical_memory_one checkState y).mpr h
  · intro k hk
    exact (memory_gram_iff k hk checkState checkState (fun i => (check_states i).1)).symm.trans
      (check_memory_exact k)

end QuantumCommon
