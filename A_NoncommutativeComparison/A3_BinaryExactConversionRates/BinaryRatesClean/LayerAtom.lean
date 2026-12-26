import Restoration
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology


structure Atom (c : L → ℝ) (X Y : Packet L) (n : ℕ) where
  U : Matrix (Fin n → Y.D) ↥(typeSet X.D n) ℂ
  b : ℝ
  s : L → ℝ
  positive : 0 < b
  bound : Uᴴ * U ≤ b • (1:Sq ↥(typeSet X.D n))
  nn : ∀ i, 0 ≤ s i
  order : ∀ i, U * symAct (X.val i) n * Uᴴ ≤ s i • tensorPowerMat (Y.val i) n
  valid : 0 < weightFactor c s

variable {n : ℕ}
def Atom.gram (v : Atom c X Y n) := v.Uᴴ * v.U

def Atom.mass (v : Atom c X Y n) (θ : ℝ) := v.b ^ (1-θ) * weightFactor c v.s ^ θ

theorem Atom.mass_pos (v : Atom c X Y n) (θ : ℝ) : 0 < v.mass θ :=
  mul_pos (rpow_pos_of_pos v.positive _) (rpow_pos_of_pos v.valid _)

end NearForms
#print axioms NearForms.Atom
#print axioms NearForms.Atom.gram
#print axioms NearForms.Atom.mass
#print axioms NearForms.Atom.mass_pos
