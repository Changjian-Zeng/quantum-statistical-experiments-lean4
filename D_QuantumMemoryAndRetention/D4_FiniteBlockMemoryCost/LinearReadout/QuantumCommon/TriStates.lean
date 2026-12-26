import QuantumCommon.TriData

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

theorem triX_pd (i : Fin 3) : (triX i).PosDef := by
  unfold triX
  apply (Matrix.PosDef.one.add_posSemidef (vecProj_posSemidef (triVec i))).smul
  norm_num [Complex.pos_iff]

theorem triX_trace (i : Fin 3) : (triX i).trace = 1 := by
  fin_cases i <;> norm_num [triX, triVec, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    vecProj_apply, Matrix.one_apply]

theorem triX_faithful : QuantumCat.IsFaithfulExperiment triX :=
  fun i => ⟨(zero_pd_iff _).mpr (triX_pd i), triX_trace i⟩

theorem triD_psd (i : Fin 3) : (triD i).PosSemidef := by
  have hp : (diagonal (triVec i)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro j
    unfold triVec
    split <;> simp
  exact hp.smul (by norm_num [Complex.nonneg_iff] : (0:ℂ) ≤ (2:ℂ)⁻¹)

theorem triD_trace (i : Fin 3) : (triD i).trace = 1 := by
  fin_cases i <;> norm_num [triD, triVec, Matrix.trace, Matrix.diag, Fin.sum_univ_three]

theorem triD_overlap (i j : Fin 3) :
    (triD i * triD j).trace = if i = j then (2:ℂ)⁻¹ else (4:ℂ)⁻¹ := by
  simp only [triD, Matrix.smul_mul, Matrix.mul_smul, diagonal_mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [triVec, Matrix.trace, Matrix.diag, Fin.sum_univ_three]

theorem triD_nonorthogonal : QuantumCat.IsPairwiseNonOrthogonal triD := by
  refine ⟨by decide, fun i => ⟨(zero_psd_iff _).mpr (triD_psd i), triD_trace i⟩, ?_⟩
  intro i j
  rw [triD_overlap]
  split <;> norm_num

end QuantumCommon
