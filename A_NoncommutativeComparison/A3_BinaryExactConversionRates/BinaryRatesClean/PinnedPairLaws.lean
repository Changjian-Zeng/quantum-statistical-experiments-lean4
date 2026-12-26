import PinnedPairBase
import PacketLaws

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet sum_comm_mat sum_assoc_mat sum_zero_mat kron_comm kron_assoc
  mul_one_mat mul_zero_mat mul_add_mat)

theorem packet_add_comm (X Y : Packet (Fin 2)) :
    Mutual (X.sum Y) (Y.sum X) := by
  apply pair_reindex (Equiv.sumComm X.D Y.D)
  exact fun i => sum_comm_mat (X.val i) (Y.val i)

theorem packet_add_assoc (X Y Z : Packet (Fin 2)) :
    Mutual ((X.sum Y).sum Z) (X.sum (Y.sum Z)) := by
  apply pair_reindex (Equiv.sumAssoc X.D Y.D Z.D)
  exact fun i => sum_assoc_mat (X.val i) (Y.val i) (Z.val i)

theorem packet_add_zero (X : Packet (Fin 2)) :
    Mutual (X.sum (Packet.zero (Fin 2))) X := by
  apply pair_reindex (Equiv.sumEmpty X.D Empty)
  exact fun i => sum_zero_mat (X.val i)

theorem packet_mul_comm (X Y : Packet (Fin 2)) :
    Mutual (X.prod Y) (Y.prod X) := by
  apply pair_reindex (Equiv.prodComm X.D Y.D)
  exact fun i => kron_comm (Y.val i) (X.val i)

theorem packet_mul_assoc (X Y Z : Packet (Fin 2)) :
    Mutual ((X.prod Y).prod Z) (X.prod (Y.prod Z)) := by
  apply pair_reindex (Equiv.prodAssoc X.D Y.D Z.D)
  exact fun i => kron_assoc (X.val i) (Y.val i) (Z.val i)

theorem packet_mul_one (X : Packet (Fin 2)) :
    Mutual (X.prod (Packet.one (Fin 2))) X := by
  apply pair_reindex (Equiv.prodPUnit X.D)
  exact fun i => mul_one_mat (X.val i)

theorem packet_mul_zero (X : Packet (Fin 2)) :
    Mutual (X.prod (Packet.zero (Fin 2))) (Packet.zero (Fin 2)) := by
  apply pair_reindex (Equiv.prodEmpty X.D)
  exact fun i => mul_zero_mat (X.val i)

theorem packet_mul_add (X Y Z : Packet (Fin 2)) :
    Mutual (X.prod (Y.sum Z)) ((X.prod Y).sum (X.prod Z)) := by
  apply pair_reindex (Equiv.prodSumDistrib X.D Y.D Z.D)
  exact fun i => mul_add_mat (X.val i) (Y.val i) (Z.val i)

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.packet_add_comm
#print axioms PinnedRates.Faithful.packet_add_assoc
#print axioms PinnedRates.Faithful.packet_add_zero
#print axioms PinnedRates.Faithful.packet_mul_comm
#print axioms PinnedRates.Faithful.packet_mul_assoc
#print axioms PinnedRates.Faithful.packet_mul_one
#print axioms PinnedRates.Faithful.packet_mul_zero
#print axioms PinnedRates.Faithful.packet_mul_add
