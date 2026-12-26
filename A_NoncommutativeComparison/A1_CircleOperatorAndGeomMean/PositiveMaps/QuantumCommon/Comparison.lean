import QuantumCommon.ReadoutTranspose
import QuantumCommon.TransposeTest
import QuantumCommon.KrausBridge
import QuantumCommon.PositiveOrder

namespace QuantumCommon
open Matrix BlockDiagMemory
open QuantumUnified.CircleTranspose

/-- A single output distribution family must be realised jointly for all rows.
The channel can depend on the input length and on the chosen task. -/
def SameClassicalBlocks {ι ο τ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ο] [DecidableEq ο] (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) : Prop :=
  ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α] (p : τ → α → ℂ),
    Exact (fun i => tensorPowerMat (X i) n) (fun i => diagonal (p i)) ↔
    Exact (fun i => tensorPowerMat (Y i) n) (fun i => diagonal (p i))

theorem transpose_same_classical {ι τ : Type} [Fintype ι] [DecidableEq ι]
    (X : τ → Matrix ι ι ℂ) : SameClassicalBlocks X (fun i => (X i)ᵀ) := by
  intro n α _ _ p
  exact (transpose_readout_iff (fun i => tensorPowerMat (X i) n) p).symm

/-- The explicit faithful pair has identical finite classical output tasks
at every block length, but no one-copy channel in either direction. -/
theorem q13_common_separation :
    let X := q13GaussianExp
    let Y := QuantumUnified.expTranspose X
    (∀ i, IsFaithfulState (X i)) ∧ (∀ i, IsFaithfulState (Y i)) ∧
    PositiveExact X Y ∧ PositiveExact Y X ∧ SameClassicalBlocks X Y ∧
    ¬ Exact X Y ∧ ¬ Exact Y X := by
  obtain ⟨hx, hy, hxy, hyx, hf, hr⟩ := q13_separation
  exact ⟨(unified_faithful_iff _).mp hx, (unified_faithful_iff _).mp hy,
    (unified_ptp_iff _ _).mp hxy, (unified_ptp_iff _ _).mp hyx,
    transpose_same_classical _, (unified_exact_iff _ _).not.mp hf,
    (unified_exact_iff _ _).not.mp hr⟩

/-- No fixed finite classical test suite, nor even all such tests on all
tensor powers, suffices for this one-copy comparison. -/
theorem classical_blocks_insufficient :
    ∃ X Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i, IsFaithfulState (X i)) ∧ (∀ i, IsFaithfulState (Y i)) ∧
      PositiveExact X Y ∧ PositiveExact Y X ∧ SameClassicalBlocks X Y ∧
      ¬ Exact X Y ∧ ¬ Exact Y X :=
  ⟨q13GaussianExp, QuantumUnified.expTranspose q13GaussianExp, q13_common_separation⟩

end QuantumCommon
