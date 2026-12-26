import PacketBase
import UnitFactors
import UnitScalar

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder NNReal
set_option maxHeartbeats 1600000

variable {L : Type} [Finite L] {w : L → ℝ}

theorem packet_bounds (hw : OpenPowers w) (X : Packet L) [Nonempty X.D] :
    ∃ t : ℝ≥0, 0 < t ∧ Across w X.val (unitFactor w t) ∧
      Across w (Packet.one L).val (fun i => exp (-w i * log t / 2) • X.val i) := by
  choose M hp hM using fun i => factor_label (X.hp i) (hw i).2.2
  obtain ⟨b,_,a,c⟩ := unit_factors hw hp
  simp only [hM] at a c
  refine ⟨⟨exp b,(exp_pos _).le⟩,exp_pos _,?_,?_⟩
  · unfold unitFactor
    change Across w X.val (fun i => exp (-w i * log (exp b) / 2) • (1:Sq Unit))
    rwa [log_exp]
  · change Across w (fun _ => (1:Sq Unit)) (fun i => exp (-w i * log (exp b) / 2) • X.val i)
    rwa [log_exp]

theorem packet_upper (hw : OpenPowers w) (X : Packet L) :
    ∃ t : ℝ≥0, 0 < t ∧ Across w X.val (unitFactor w t) := by
  cases isEmpty_or_nonempty X.D with
  | inl h => exact ⟨1,zero_lt_one,empty_across _ _ _⟩
  | inr h =>
    obtain ⟨t,ht,a,_⟩ := packet_bounds hw X
    exact ⟨t,ht,a⟩

theorem packet_lower (hw : OpenPowers w) (X : Packet L) [Nonempty X.D] :
    ∃ t : ℝ≥0, 0 < t ∧
      Across w (Packet.one L).val (fun i => exp (-w i * log t / 2) • X.val i) := by
  obtain ⟨t,ht,_,a⟩ := packet_bounds hw X
  exact ⟨t,ht,a⟩

end JointGrid
#print axioms JointGrid.packet_bounds
#print axioms JointGrid.packet_upper
#print axioms JointGrid.packet_lower
