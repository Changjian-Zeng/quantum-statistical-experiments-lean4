import QuantumCommon.Core

/-! Composition preserves a bound on each middle Kraus rank. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

theorem spin_channel_rank {X G Y Z : Type} [Fintype X] [Fintype G] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq G] [DecidableEq Y] [DecidableEq Z]
    (Φ : CPTPMap Y Z) (K : CPTPMap G Y) (Ψ : CPTPMap X G)
    {k : ℕ} (hk : ∀ i, (K.kraus i).rank ≤ k) :
    ∀ i, (((Φ.comp K).comp Ψ).kraus i).rank ≤ k := by
  intro i
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (hk _))

end QuantumCommon

