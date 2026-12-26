import QuantumCommon.AngleData

/-! The two preparations have the same public vector and distinct,
nonorthogonal private directions. All constants are exact. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

private def alphaA : ℝ := Real.sqrt (2/5)
private def betaA : ℝ := Real.sqrt (3/5)

def angleFrame (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  let a : ℂ := ↑alphaA
  let b : ℂ := ↑betaA
  ![!![a,0,0; 0,b,0; 0,0,0],
    !![a,0,0; 0,4*b/5,0; 0,3*b/5,0]] i

def angleInput (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![2/5,0,0; 0,3/5,0; 0,0,0],
    !![2/5,0,0; 0,48/125,36/125; 0,36/125,27/125]] i

def angleSource (n : ℕ) (i : Fin 2) := tensorPowerMat (angleInput i) n

private theorem a2 : (↑alphaA : ℂ)^2 = 2/5 := by
  unfold alphaA
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem b2 : (↑betaA : ℂ)^2 = 3/5 := by
  unfold betaA
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem angle_factor (i : Fin 2) :
    angleFrame i * (angleFrame i)ᴴ = angleInput i := by
  ext j k
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [angleFrame, angleInput, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_three, RCLike.star_def, map_ofNat] <;>
    ring_nf <;> norm_num [a2,b2]

theorem angle_inner : ((angleFrame 0)ᴴ * angleFrame 1).trace = 22/25 := by
  simp only [trace, diag_apply, Matrix.mul_apply]
  norm_num [angleFrame, trace, Matrix.mul_apply, conjTranspose_apply,
    Fin.sum_univ_three, RCLike.star_def, map_ofNat]
  ring_nf
  norm_num [a2,b2]

theorem angle_input_state (i : Fin 2) : IsQuantumState (angleInput i) := by
  refine ⟨by rw [← angle_factor]; exact posSemidef_self_mul_conjTranspose _, ?_⟩
  fin_cases i <;> norm_num [angleInput, trace, Fin.sum_univ_three]

end QuantumCommon
