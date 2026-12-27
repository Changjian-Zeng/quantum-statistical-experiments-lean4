import TableRepeat
import PacketComparison

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon OrderFamily Real
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 550000
variable {T : Type} {X Y : States T} {R : ℝ}

variable [Fintype T]

theorem tangent_of_equal
    (e : ∀ U V : States T, lowerTables U.val.val V.val.val 1 → tangent_tests U V 1)
    (lo : lowerTables X.val.val Y.val.val R) (hr : 0 ≤ R) :
    tangent_tests X Y R := by
  intro b D r
  refine direction_of_repeat (X := X) (Y := Y) (g := fun A => D A.val.val)
    (fun A B p => r.mono B.val.val A.val.val p) (fun A B => ?_) hr ?_
  · change D (A.val.val.prod B.val.val) = _
    rw [r.mul,rowTrace,rowTrace,A.property,B.property,Complex.one_re,one_mul,one_mul,add_comm]
  intro n m _ hm
  simpa only [one_mul] using e _ _ (lower_powers lo hm) b D r

end PacketSystems
