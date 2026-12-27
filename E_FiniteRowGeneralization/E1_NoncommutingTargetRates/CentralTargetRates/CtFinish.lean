import CtFinishRows
import InteriorArcs

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped ENNReal
variable {T I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

variable [Nonempty I] [Nonempty J] [Fintype T] [DecidableEq T] [Nonempty T]
    {τ : Sq I} {σ : Sq J}

theorem central_target_rate (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hτ : BlockDiagMemory.IsFaithfulState τ) (hσ : BlockDiagMemory.IsFaithfulState σ)
    (hc : Central Y) :
    asymptoticRateOf (plainBlocks X Y) = freeRate X Y ∧
      freeRate X Y = ⨅ b : Set.Ioo (0:ℝ) 1, ⨆ t : Set.Ioo (0:ℝ) 1,
        PacketSystems.arcInf (PacketSystems.inside hx hτ t) (PacketSystems.inside hy hσ b) :=
  ⟨central_rate_eq_free hx hy hc, PacketSystems.interior_formula hx hy hτ hσ⟩

end CentralTargetRates
