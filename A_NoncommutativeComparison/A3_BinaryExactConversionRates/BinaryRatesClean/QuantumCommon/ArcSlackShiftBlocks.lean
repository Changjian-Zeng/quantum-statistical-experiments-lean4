import QuantumCommon.ArcSlackShift
import QuantumCommon.ArcRootWordRecovery

/-! Shifted word powers certify a pair of opposite exact block conversions. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 900000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}

theorem arcSlackShift_state (hx : ∀ i, State (X i)) (n : ℕ) (i : τ) :
    State (tensorPowerMat (X i) n) :=
  ⟨tensorPowerMat_posDef (hx i).1 n, by rw [tensorPowerMat_trace,(hx i).2,one_pow]⟩

theorem arcSlackShift_blocks (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    {q p : ℕ} (he : ∀ l, arcRootShifted X u l ^ q = arcRootShifted Y u l ^ p) :
    plainBlocks X Y q p ∧ plainBlocks Y X p q := by
  apply arcRootShifted_recovery (u := u) (arcSlackShift_state hx q) (arcSlackShift_state hy p)
  intro l
  rw [arcSlackShift_power u (hx u).1,arcSlackShift_power u (hy u).1,he]

end QuantumCommon
