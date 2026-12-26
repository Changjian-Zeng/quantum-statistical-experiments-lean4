import PinnedCompare
import PacketLaws

noncomputable section
namespace PinnedRates
open JointGrid (Packet OpenPowers sum_comm_mat sum_assoc_mat sum_zero_mat kron_comm kron_assoc
  mul_one_mat mul_zero_mat mul_add_mat)

variable {L : Type} {w : L → ℝ}

theorem packet_add_comm (hw : OpenPowers w) (X Y : Packet (Option L)) :
    PairEq w (X.sum Y) (Y.sum X) := by
  apply pair_move hw (Equiv.sumComm X.D Y.D)
  exact fun i => sum_comm_mat (X.val i) (Y.val i)

theorem packet_add_assoc (hw : OpenPowers w) (X Y Z : Packet (Option L)) :
    PairEq w ((X.sum Y).sum Z) (X.sum (Y.sum Z)) := by
  apply pair_move hw (Equiv.sumAssoc X.D Y.D Z.D)
  exact fun i => sum_assoc_mat (X.val i) (Y.val i) (Z.val i)

theorem packet_add_zero (hw : OpenPowers w) (X : Packet (Option L)) :
    PairEq w (X.sum (Packet.zero (Option L))) X := by
  apply pair_move hw (Equiv.sumEmpty X.D Empty)
  exact fun i => sum_zero_mat (X.val i)

theorem packet_mul_comm (hw : OpenPowers w) (X Y : Packet (Option L)) :
    PairEq w (X.prod Y) (Y.prod X) := by
  apply pair_move hw (Equiv.prodComm X.D Y.D)
  exact fun i => kron_comm (Y.val i) (X.val i)

theorem packet_mul_assoc (hw : OpenPowers w) (X Y Z : Packet (Option L)) :
    PairEq w ((X.prod Y).prod Z) (X.prod (Y.prod Z)) := by
  apply pair_move hw (Equiv.prodAssoc X.D Y.D Z.D)
  exact fun i => kron_assoc (X.val i) (Y.val i) (Z.val i)

theorem packet_mul_one (hw : OpenPowers w) (X : Packet (Option L)) :
    PairEq w (X.prod (Packet.one (Option L))) X := by
  apply pair_move hw (Equiv.prodPUnit X.D)
  exact fun i => mul_one_mat (X.val i)

theorem packet_mul_zero (hw : OpenPowers w) (X : Packet (Option L)) :
    PairEq w (X.prod (Packet.zero (Option L))) (Packet.zero (Option L)) := by
  apply pair_move hw (Equiv.prodEmpty X.D)
  exact fun i => mul_zero_mat (X.val i)

theorem packet_mul_add (hw : OpenPowers w) (X Y Z : Packet (Option L)) :
    PairEq w (X.prod (Y.sum Z)) ((X.prod Y).sum (X.prod Z)) := by
  apply pair_move hw (Equiv.prodSumDistrib X.D Y.D Z.D)
  exact fun i => mul_add_mat (X.val i) (Y.val i) (Z.val i)

end PinnedRates
#print axioms PinnedRates.packet_add_comm
#print axioms PinnedRates.packet_add_assoc
#print axioms PinnedRates.packet_add_zero
#print axioms PinnedRates.packet_mul_comm
#print axioms PinnedRates.packet_mul_assoc
#print axioms PinnedRates.packet_mul_one
#print axioms PinnedRates.packet_mul_zero
#print axioms PinnedRates.packet_mul_add
