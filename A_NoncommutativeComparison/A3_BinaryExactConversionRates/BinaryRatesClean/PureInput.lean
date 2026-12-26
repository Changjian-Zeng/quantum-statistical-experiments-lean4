import DimensionBound

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def omega (D : Type) [Fintype D] [DecidableEq D] (p : D × D) : ℂ :=
  if p.1 = p.2 then ((Real.sqrt (Fintype.card D) : ℂ))⁻¹ else 0

def paired {D E : Type} (x : D → ℂ) (y : E → ℂ) (p : D × E) : ℂ :=
  x p.1 * y p.2

end ExteriorPowers
#print axioms ExteriorPowers.omega
#print axioms ExteriorPowers.paired
