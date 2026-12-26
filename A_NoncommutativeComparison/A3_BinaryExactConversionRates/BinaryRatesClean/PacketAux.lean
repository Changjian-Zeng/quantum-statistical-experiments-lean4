import PacketBounds
import NetIndex

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I L : Type} [Fintype I] [DecidableEq I] {w : L → ℝ}

def chartPacket {Z : Fin 2 → Sq I} (u : WordFixed.Charts Z)
    (hz : ∀ i, IsQuantumState (Z i)) {k : ℕ} (hk : 2 ≤ k) : Packet (Slots k) where
  D := u.F
  val := factorAt u k
  hp := by
    intro l
    obtain ⟨M,hp,e⟩ := chart_label u hz l.1 (slots_open hk l).2.2
    obtain ⟨P,v,p,hv,f⟩ := mass_spectrum hp
    rw [factorAt,← e,← f,mass_power p hv]
    exact eval_definite (fun i => (atAngle_proj_pos (p.herm i) (p.idem i)).nonneg)
      p.total (fun i => rpow_pos_of_pos (hv i) _)

theorem aux_from_packet {X Y Z : Packet L} (hw : OpenPowers w) [Nonempty Z.D] {t : ℝ}
    (rel : Across w (X.prod Z).val (fun i => exp (-w i*t/2) • (Y.prod Z).val i)) :
    SingleAux X.val Y.val w t := by
  choose M hp hM using fun i => factor_label (Z.hp i) (hw i).2.2
  obtain ⟨Φ,hΦ⟩ := rel
  refine ⟨Z.D,Z.fd,Z.dd,‹Nonempty Z.D›,M,Φ,hp,?_⟩
  intro i
  rw [hM]
  exact (full_scale (hw i).2.1).mp (hΦ i)

theorem packet_zero (hw : OpenPowers w) (X : Packet L) [IsEmpty X.D] :
    Equivalent w X (Packet.zero L) :=
  equiv_move hw (Equiv.equivOfIsEmpty X.D Empty) (fun _ => Subsingleton.elim _ _)

end JointGrid
#print axioms JointGrid.chartPacket
#print axioms JointGrid.aux_from_packet
#print axioms JointGrid.packet_zero
