import CompleteStep
import GaugeAction

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert Real BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {D O J : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J] {X : Sq D} {Y : Sq O} {s t : ℝ}

theorem full_scale {Φ : CPTPMap D O} (hu : s < 1) :
    Full Φ X (Real.exp (-s*t/2) • Y) s 0 ↔ Full Φ X Y s t := by
  unfold Full Point
  refine forall_congr' fun I => forall_congr' fun fi => forall_congr' fun di =>
    forall_congr' fun T => forall_congr' fun ht => ?_
  have h := ((amp I Φ).apply_posSemidef ht).mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ Y)
  rw [mul_zero,exp_zero,one_mul,kronecker_smul,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Real.exp_add,
    show -s*t/2 + -s*t/2 = -s*t by ring,gauge_scale (exp_pos _).le h hu]

theorem full_tensor_scale {Φ : CPTPMap (D × J) (O × J)} (hu : s < 1) (Z : Sq J) :
    Full Φ (X ⊗ₖ Z) ((Real.exp (-s*t/2) • Y) ⊗ₖ Z) s 0 ↔
      Full Φ (X ⊗ₖ Z) (Y ⊗ₖ Z) s t := by
  rw [smul_kronecker,full_scale hu]

end JointGrid
#print axioms JointGrid.full_scale
#print axioms JointGrid.full_tensor_scale
