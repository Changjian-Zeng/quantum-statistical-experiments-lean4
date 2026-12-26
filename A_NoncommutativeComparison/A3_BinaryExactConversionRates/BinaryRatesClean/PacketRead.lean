import PacketAux
import ScalarPacket
noncomputable section
namespace JointGrid
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

open scoped NNReal
variable {L : Type} {w : L → ℝ}

structure Reading (w : L → ℝ) (f : Packet L → ℝ) : Prop where
  one : f (Packet.one L) = 1
  add : ∀ X Y, f (X.sum Y) = f X + f Y
  mul : ∀ X Y, f (X.prod Y) = f X * f Y
  mono : ∀ {X Y : Packet L}, Across w X.val Y.val → f X ≤ f Y

def AllReadings (w : L → ℝ) (X Y : Packet L) : Prop :=
  ∀ f : Packet L → ℝ, Reading w f → f X ≤ f Y

theorem Reading.equal {f : Packet L → ℝ} (r : Reading w f)
    {X Y : Packet L} (e : Equivalent w X Y) : f X = f Y :=
  le_antisymm (r.mono e.1) (r.mono e.2)

end JointGrid
#print axioms JointGrid.Reading
#print axioms JointGrid.AllReadings
#print axioms JointGrid.Reading.equal
