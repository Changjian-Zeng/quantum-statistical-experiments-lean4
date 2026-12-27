import TableDirections
import OrderDrift

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon OrderFamily Real
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 550000
variable {T : Type} {X Y : States T} {R : ℝ}

theorem tangent_direction [Fintype T] (respect : Respects X Y) (hr : 0 ≤ R)
    (h : ∀ f : States T → ℝ, Stable X f → R * f Y ≤ f X)
    {b : T} {D : Packet T → ℝ} (r : OrderFamily.Tangent b D) :
    R * D Y.val.val ≤ D X.val.val := by
  refine directional_bound respect hr h (g := fun A => D A.val.val)
    (fun A B e => r.mono B.val.val A.val.val e) (fun A B => ?_)
  change D (A.val.val.prod B.val.val) = _
  rw [r.mul,rowTrace,rowTrace,A.property,B.property,Complex.one_re,one_mul,one_mul,add_comm]

end PacketSystems
