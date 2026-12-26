import BlockSupply

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge
open scoped MatrixOrder ComplexOrder

variable {I F E : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    [Fintype E] {W : E → Matrix I F ℂ} {Z : Sq I}

theorem weight_factor (h : LeftData W) (hz : Z ∈ leftSpace W) (ha : Zᴴ ∈ leftSpace W)
    (s : ℝ) :
    weightedForm (colMass W) s Z = massPower (colMass W) s * (Zᴴ * Z) := by
  have comm : colMass W * Zᴴ = Zᴴ * colMass W :=
    left_commute h.gram ha (by rw [conjTranspose_conjTranspose]; exact hz)
  rw [weightedForm, ← RegularBridge.mass_commute h.hp comm s, Matrix.mul_assoc]

end WordFixed
#print axioms WordFixed.weight_factor
