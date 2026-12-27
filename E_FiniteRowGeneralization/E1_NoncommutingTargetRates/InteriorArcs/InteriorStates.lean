import InteriorTarget
import PacketArcThreshold

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon CongruentForms
open OrderFamily Filter Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1100000
open CatalystCenterPetz
open scoped ENNReal
variable {T I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J] {X : T → Sq I} {Y : T → Sq J}
    {τ : Sq I} {σ : Sq J}

def inside (hx : ∀ i, IsQuantumState (X i)) (hτ : IsFaithfulState τ)
    (t : Set.Ioo (0:ℝ) 1) : States T :=
  ⟨⟨packetOf (mixedRows X τ t) (fun i => (mixedRows_faithful hx hτ t.2 i).1),
    inferInstanceAs (Nonempty I)⟩,fun i => (mixedRows_faithful hx hτ t.2 i).2⟩

theorem inside_rows (hx : ∀ i, IsQuantumState (X i)) (hτ : IsFaithfulState τ)
    (t : Set.Ioo (0:ℝ) 1) : (inside hx hτ t).val.val.val = mixedRows X τ t := rfl

end PacketSystems
