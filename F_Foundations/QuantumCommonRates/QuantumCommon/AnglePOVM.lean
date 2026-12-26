import QuantumCommon.AngleSource

/-! Exact effects for the public/left/right measurement. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

def angleEffect (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![1,0,0; 0,4/5,4/15; 0,4/15,4/45],
    !![0,0,0; 0,1/5,-4/15; 0,-4/15,16/45],
    !![0,0,0; 0,0,0; 0,0,5/9]] j

theorem angle_effect_pos (j : Fin 3) : (angleEffect j).PosSemidef := by
  let B : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
    ![!![0,0,0; 0,6,2; 0,0,0], !![0,0,0; 0,3,-4; 0,0,0], !![0,0,0; 0,0,5; 0,0,0]]
  let C : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
    fun t => if t = 0 then single 0 0 1 else 0
  have eq : angleEffect j = (C j)ᴴ * C j + (1/45:ℝ) • ((B j)ᴴ * B j) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three]
    fin_cases j <;> fin_cases x <;> fin_cases y <;>
      norm_num [angleEffect,B,C,Matrix.single_apply, RCLike.star_def, map_ofNat,
        Complex.real_smul]
  rw [eq]
  exact (posSemidef_conjTranspose_mul_self _).add
    ((posSemidef_conjTranspose_mul_self _).smul (by norm_num : (0:ℝ) ≤ 1/45))

theorem angle_effect_sum : (∑ j, angleEffect j) = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [angleEffect, Fin.sum_univ_three, Matrix.one_apply]

theorem angle_effect_probs (i : Fin 2) (j : Fin 3) :
    (angleEffect j * angleInput i).trace = ↑(angleLaw (22/25) i j) := by
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [angleEffect,angleInput,angleLaw]

theorem angle_measure :
    Exact angleInput (fun i => diagLaw (angleLaw (22/25) i)) := by
  obtain ⟨Φ,h⟩ := QuantumErasure.channel_of_effects angleEffect angle_effect_pos angle_effect_sum
  exact ⟨Φ, fun i => by rw [h, funext (angle_effect_probs i)]; rfl⟩

end QuantumCommon
