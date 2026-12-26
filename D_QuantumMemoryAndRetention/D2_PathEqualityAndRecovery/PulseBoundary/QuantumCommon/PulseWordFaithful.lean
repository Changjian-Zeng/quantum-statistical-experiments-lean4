import QuantumCommon.PulseWord

noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {J : Type} [Fintype J] [DecidableEq J]

theorem pulse_spectral_positive (U : unitaryGroup J ℂ) (f : J → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = 0) {i : J} (hi : f i = 1)
    {σ : Matrix J J ℂ} (hs : σ.PosDef) :
    0 < trace (Unitary.conjStarAlgAut ℂ (Matrix J J ℂ) U (diagonal f) * σ) := by
  let V : Matrix J J ℂ := U
  have hV : (Vᴴ * σ * V).PosDef :=
    hs.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit Unitary.isUnit_coe)
  have he : trace (V * diagonal f * Vᴴ * σ) = trace (diagonal f * (Vᴴ * σ * V)) := by
    rw [Matrix.mul_assoc V, Matrix.mul_assoc V, Matrix.trace_mul_comm V,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  change 0 < trace (V * diagonal f * Vᴴ * σ)
  rw [he]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  apply Finset.sum_pos'
  · intro j _
    rcases hf j with hj | hj
    · rw [hj, one_mul]
      exact hV.diag_pos.le
    rw [hj, zero_mul]
  · refine ⟨i,Finset.mem_univ _,?_⟩
    rw [hi, one_mul]
    exact hV.diag_pos

end QuantumCommon
