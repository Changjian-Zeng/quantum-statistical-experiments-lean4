import PeakConclusion
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

def effect (v : D → ℂ) : Sq D := vecMulVec v (star v)

def pureCoord (n : ℕ) (x : D → ℂ) (t : ↥(typeSet D n)) : ℂ :=
  (Real.sqrt (multiplicity n t.val) : ℂ) * ∏ i, x i ^ t.val i

end RayForms
#print axioms RayForms.effect
#print axioms RayForms.pureCoord
