import QuantumCommon.WaveBranch

/-! Orthogonal projections are contractions. -/
namespace QuantumCommon
open Matrix

variable {F : Type} [Fintype F]

theorem wave_contract (Q : Matrix F F ℂ) (h : Q.IsHermitian) (hi : Q * Q = Q)
    (x : F → ℂ) : waveNorm (Q *ᵥ x) ≤ waveNorm x := by
  classical
  let K : Fin 2 → Matrix F F ℂ := ![Q, 1 - Q]
  have hc : ∑ j, (K j)ᴴ * K j = 1 := by
    rw [Fin.sum_univ_two]
    change Qᴴ * Q + (1 - Q)ᴴ * (1 - Q) = 1
    rw [conjTranspose_sub, conjTranspose_one, h.eq, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero, add_sub_cancel]
  have he := wave_kraus K hc x
  rw [Fin.sum_univ_two] at he
  exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq he)
    (waveNorm_nonneg _)

end QuantumCommon
