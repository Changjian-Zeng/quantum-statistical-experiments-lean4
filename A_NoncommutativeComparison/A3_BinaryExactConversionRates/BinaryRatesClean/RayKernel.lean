import RayTensor
import RayTraceBound
import RayVector

noncomputable section
namespace RayForms
open Matrix QCert QuantumCommon BlockDiagMemory CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 700000

variable {D E : Type} [Fintype E] [DecidableEq E] {A : Sq D} {B : Sq E}

theorem kernel_pos (ha : A.PosDef) (hb : B.PosDef) :
    ((A.map star) ⊗ₖ B⁻¹).PosDef := by
  have e : A.map star = Aᵀ := by
    ext x y : 1
    exact congrArg (fun C : Sq D => C y x) ha.isHermitian.eq
  rw [e]
  exact ha.transpose.kronecker hb.inv

variable [Fintype D] [DecidableEq D]

theorem kernel_bound (ha : A.PosDef) (hb : B.PosDef) (n : ℕ) (j : (Fin n → D × E) → ℂ) :
    0 ≤ (star j ⬝ᵥ (tensorPowerMat ((A.map star) ⊗ₖ B⁻¹) n *ᵥ j)).re ∧
      (RayForms.unpack j * symColumn D n) * symAct A n * (RayForms.unpack j * symColumn D n)ᴴ ≤
        (star j ⬝ᵥ (tensorPowerMat ((A.map star) ⊗ₖ B⁻¹) n *ᵥ j)).re • tensorPowerMat B n := by
  rw [unpack_trace ha,← ray_inverse hb]
  have h := trace_bound (tensorPowerMat_posDef ha n) (tensorPowerMat_posDef hb n) (RayForms.unpack j)
  refine ⟨h.1,le_trans ?_ h.2⟩
  have e := (Matrix.le_iff.mp (column_order ha n)).mul_mul_conjTranspose_same (RayForms.unpack j)
  rw [Matrix.mul_sub,Matrix.sub_mul] at e
  simpa only [conjTranspose_mul,Matrix.mul_assoc] using Matrix.le_iff.mpr e

end RayForms
#print axioms RayForms.kernel_pos
#print axioms RayForms.kernel_bound
