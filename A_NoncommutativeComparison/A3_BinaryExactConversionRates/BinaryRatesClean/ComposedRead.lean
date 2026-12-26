import ExactPair
import SandwichTrace
import ReadOrder

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {F D J O U : Type} [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]

omit [Fintype F] [DecidableEq F] in
theorem pure_pos (z : F → ℂ) : (vecMulVec z (star z)).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star z

theorem trace_read (R : CPTPMap F O) (z : F → ℂ) (Q : Sq O) :
    (star z ⬝ᵥ (meanDualApply R Q *ᵥ z)).re =
      (Q * R.apply (vecMulVec z (star z))).trace.re := by
  rw [← mean_dual_pairing,Matrix.mul_vecMulVec]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec_apply,dotProduct,mul_comm]

def compressed (R : CPTPMap F (D × J)) (Γ : CPTPMap D O) (C : CPTPMap O U) :
    CPTPMap F U := C.comp (Γ.comp ((partialChannel D J).comp R))

theorem compose_read (R : CPTPMap F (D × J)) (Γ : CPTPMap D O) (C : CPTPMap O U)
    (z : F → ℂ) (Q : Sq U) :
    (star z ⬝ᵥ (meanDualApply (compressed R Γ C) Q *ᵥ z)).re =
      (meanDualApply C Q * Γ.apply ((partialChannel D J).apply
        (R.apply (vecMulVec z (star z))))).trace.re := by
  rw [trace_read,compressed,CPTPMap.comp_apply,CPTPMap.comp_apply,CPTPMap.comp_apply,
    mean_dual_pairing]

end RegularBridge
#print axioms RegularBridge.pure_pos
#print axioms RegularBridge.trace_read
#print axioms RegularBridge.compressed
#print axioms RegularBridge.compose_read
