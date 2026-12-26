import RepeatMap

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers RayForms Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {m n : ℕ}

theorem repeat_order {A : Sq D} {B : Sq E} (ha : A.PosDef)
    {U : Matrix (Fin m → E) ↥(typeSet D m) ℂ} {V : Matrix (Fin n → E) ↥(typeSet D n) ℂ}
    {s t : ℝ} (hu : U * symAct A m * Uᴴ ≤ s • tensorPowerMat B m)
    (hv : V * symAct A n * Vᴴ ≤ t • tensorPowerMat B n) :
    repeatMap U V * symAct A (m+n) * (repeatMap U V)ᴴ ≤ (s*t) • tensorPowerMat B (m+n) := by
  let W := (U ⊗ₖ V) * binarySplit D m n
  let P := permute (splitWord E m n)
  have k := tensor_order ((symAct_posDef ha m).posSemidef.mul_mul_conjTranspose_same U)
    ((symAct_posDef ha n).posSemidef.mul_mul_conjTranspose_same V) hu hv
  rw [mul_kronecker_mul,mul_kronecker_mul,← conjTranspose_kronecker,
    smul_kronecker,kronecker_smul,smul_smul] at k
  have a := (Matrix.le_iff.mp (binary_order ha m n)).mul_mul_conjTranspose_same (U ⊗ₖ V)
  rw [Matrix.mul_sub,Matrix.sub_mul] at a
  have b : W * symAct A (m+n) * Wᴴ ≤ (s*t) • (tensorPowerMat B m ⊗ₖ tensorPowerMat B n) := by
    simpa only [W,Matrix.mul_assoc,conjTranspose_mul] using (Matrix.le_iff.mpr a).trans k
  have r := (Matrix.le_iff.mp b).mul_mul_conjTranspose_same P
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    show P * (tensorPowerMat B m ⊗ₖ tensorPowerMat B n) * Pᴴ = tensorPowerMat B (m+n) by
      unfold P
      rw [permute_sandwich,← tensor_split]] at r
  simpa only [repeatMap,P,W,conjTranspose_mul,Matrix.mul_assoc] using Matrix.le_iff.mpr r

end NearForms
#print axioms NearForms.repeat_order