import PhaseProduct
import PhaseTensor
import ReadSum
import PhaseScale

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 
variable (k : PhaseLabel L) (W : Packet L)

theorem compatible_read : PeakForms.Compatible (readOp k) where
  pos := read_pos k
  add := read_sum k
  unitary := read_unitary k
  scale := read_scale k
  tensor := read_tensor_of_prod k (read_product k)

end CircleRead
#print axioms CircleRead.compatible_read
