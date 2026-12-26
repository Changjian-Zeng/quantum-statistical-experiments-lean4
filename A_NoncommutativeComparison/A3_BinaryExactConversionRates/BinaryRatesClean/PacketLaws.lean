import PacketBase
import FactorPerm

noncomputable section
namespace JointGrid

variable {L : Type} {w : L → ℝ}

theorem packet_add_comm (hw : OpenPowers w) (X Y : Packet L) :
    Equivalent w (X.sum Y) (Y.sum X) := by
  apply equiv_move hw (Equiv.sumComm X.D Y.D)
  exact fun i => sum_comm_mat (X.val i) (Y.val i)

theorem packet_add_assoc (hw : OpenPowers w) (X Y Z : Packet L) :
    Equivalent w ((X.sum Y).sum Z) (X.sum (Y.sum Z)) := by
  apply equiv_move hw (Equiv.sumAssoc X.D Y.D Z.D)
  exact fun i => sum_assoc_mat (X.val i) (Y.val i) (Z.val i)

theorem packet_add_zero (hw : OpenPowers w) (X : Packet L) :
    Equivalent w (X.sum (Packet.zero L)) X := by
  apply equiv_move hw (Equiv.sumEmpty X.D Empty)
  exact fun i => sum_zero_mat (X.val i)

theorem packet_mul_comm (hw : OpenPowers w) (X Y : Packet L) :
    Equivalent w (X.prod Y) (Y.prod X) := by
  apply equiv_move hw (Equiv.prodComm X.D Y.D)
  exact fun i => kron_comm (Y.val i) (X.val i)

theorem packet_mul_assoc (hw : OpenPowers w) (X Y Z : Packet L) :
    Equivalent w ((X.prod Y).prod Z) (X.prod (Y.prod Z)) := by
  apply equiv_move hw (Equiv.prodAssoc X.D Y.D Z.D)
  exact fun i => kron_assoc (X.val i) (Y.val i) (Z.val i)

theorem packet_mul_one (hw : OpenPowers w) (X : Packet L) :
    Equivalent w (X.prod (Packet.one L)) X := by
  apply equiv_move hw (Equiv.prodPUnit X.D)
  exact fun i => mul_one_mat (X.val i)

theorem packet_mul_zero (hw : OpenPowers w) (X : Packet L) :
    Equivalent w (X.prod (Packet.zero L)) (Packet.zero L) := by
  apply equiv_move hw (Equiv.prodEmpty X.D)
  exact fun i => mul_zero_mat (X.val i)

theorem packet_mul_add (hw : OpenPowers w) (X Y Z : Packet L) :
    Equivalent w (X.prod (Y.sum Z)) ((X.prod Y).sum (X.prod Z)) := by
  apply equiv_move hw (Equiv.prodSumDistrib X.D Y.D Z.D)
  exact fun i => mul_add_mat (X.val i) (Y.val i) (Z.val i)

end JointGrid
#print axioms JointGrid.packet_add_comm
#print axioms JointGrid.packet_add_assoc
#print axioms JointGrid.packet_add_zero
#print axioms JointGrid.packet_mul_comm
#print axioms JointGrid.packet_mul_assoc
#print axioms JointGrid.packet_mul_one
#print axioms JointGrid.packet_mul_zero
#print axioms JointGrid.packet_mul_add