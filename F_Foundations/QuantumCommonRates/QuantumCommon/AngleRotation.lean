import QuantumCommon.AngleSource

/-! Rowwise unitaries can agree on the public subspace without inducing
one channel that works for the two noncommuting inputs. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

def angleRotation (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![1,0,0; 0,1,0; 0,0,1], !![1,0,0; 0,3/5,-4/5; 0,4/5,3/5]] i

theorem angle_rotation_iso (i : Fin 2) :
    (angleRotation i)ᴴ * angleRotation i = 1 := by
  ext j k
  simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [angleRotation, Matrix.one_apply, RCLike.star_def, map_ofNat]

theorem angle_rotation_public (i : Fin 2) (j : Fin 3) :
    angleRotation i j 0 = if j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [angleRotation]

theorem angle_rotation_output (i : Fin 2) :
    angleRotation i * angleInput i * (angleRotation i)ᴴ = diagLaw (angleLaw (2/5) i) := by
  ext j k
  simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [angleRotation, angleInput, angleLaw, diagLaw, diagonal_apply,
      RCLike.star_def, map_ofNat]

theorem angle_row_isometries :
    ∃ U : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ, ∀ i, (U i)ᴴ * U i = 1 ∧
      (∀ j, U i j 0 = if j = 0 then 1 else 0) ∧
      U i * angleInput i * (U i)ᴴ = diagLaw (angleLaw (2/5) i) :=
  ⟨angleRotation, fun i =>
    ⟨angle_rotation_iso i, angle_rotation_public i, angle_rotation_output i⟩⟩

theorem angle_noncommuting :
    angleInput 0 * angleInput 1 ≠ angleInput 1 * angleInput 0 := by
  intro h
  have hu := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 1 2) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_three, angleInput] at hu

end QuantumCommon
