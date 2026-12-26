import TwinPinPhysical
import BinaryPinEdge
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
set_option maxHeartbeats 1500000
variable {U x y z : Space} {k j : ℕ}

open JointGrid (Packet)
open QuantumCommon BlockDiagMemory QCert AnchorLift Real Matrix
variable {X Y : Packet (Fin 2)}

theorem limit_pass (hx : N (tag X)) (hy : N (tag Y))
    (a : fcLimit X.val Y.val {0} = 0) (b : fcLimit X.val Y.val {1} = 0)
    (U : Space) (nu : N U) : Pass U (tag X) (tag Y) :=
  ⟨pass_power hx hy a b nu,pass_reverse hx hy b nu,pass_trace hx hy a b nu⟩

theorem pair_joint (hx : N (tag X)) (hy : N (tag Y)) (ne : tag X ≠ 1)
    (a : fcLimit X.val Y.val {0} = 0) (b : fcLimit X.val Y.val {1} = 0)
    (m : ℕ) : ∃ z : Space, z ≠ 0 ∧ Rel (tag X ^ (m+1) * z) (tag Y ^ m * z) :=
  sharp_compare hx hy ne (bound_limits hx hy a b) (limit_pass hx hy a b) m

end TwinPin
#print axioms TwinPin.limit_pass
#print axioms TwinPin.pair_joint