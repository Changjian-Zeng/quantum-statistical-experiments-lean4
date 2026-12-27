import CtFinish
import SymmetricCondition
import DirectionalCalibration

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

variable [Nonempty I] [Nonempty J] [Fintype T] [DecidableEq T] [Nonempty T]
    {τ : Sq I} {σ : Sq J}

theorem central_target_strict (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ) (hc : Central Y)
    (h : 1 < ⨅ b : Set.Ioo (0:ℝ) 1, ⨆ t : Set.Ioo (0:ℝ) 1,
      PacketSystems.arcInf (PacketSystems.inside hx hτ t) (PacketSystems.inside hy hσ b)) :
    (∀ᶠ n : ℕ in atTop, plainBlocks X Y n n) ∧
    (∀ᶠ n : ℕ in atTop, ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
      (∀ i, IsQuantumState (K i)) ∧ Exact (fun i => tensorPowerMat (X i) (n+n)) K ∧
      Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) ∧ PreparedReturn X Y := by
  obtain ⟨ho,hf⟩ := central_target_rate hx hy hτ hσ hc
  exact strict_equal_cyclic hx hy (by rw [ho,hf]; exact h)

end CentralTargetRates
