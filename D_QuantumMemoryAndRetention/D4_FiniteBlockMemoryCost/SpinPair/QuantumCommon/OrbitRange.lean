import QuantumCommon.GapRange

/-! A fixed output projection and preservation of branch weights under isometries. -/
namespace QuantumCommon
open Matrix
open scoped MatrixOrder ComplexOrder

variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]

/-- The projection depends only on the branch operator, even for a zero branch. -/
theorem orbit_range [DecidableEq F] (K : Matrix E F ℂ) :
    ∃ P : Matrix E E ℂ, P.IsHermitian ∧ P * P = P ∧ P * K = K ∧ P.rank ≤ K.rank := by
  obtain ⟨b,hb,T,R,ht,hK,_⟩ := gap_range_rank K
  refine ⟨T * Tᴴ, ?_, ?_, ?_, ?_⟩
  · exact (Matrix.posSemidef_self_mul_conjTranspose T).isHermitian
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc T Tᴴ T, ht, Matrix.mul_one]
  · rw [hK, ← Matrix.mul_assoc, Matrix.mul_assoc T Tᴴ T, ht, Matrix.mul_one]
  · exact (Matrix.rank_mul_le_left T Tᴴ).trans
      ((Matrix.rank_le_card_width T).trans (by simpa using hb))

/-- Rotating a branch by an isometry preserves its full complex trace. -/
theorem orbit_rotate [DecidableEq E] (K : Matrix E F ℂ) (U : Matrix G E ℂ)
    (R : Matrix F F ℂ) (hu : Uᴴ * U = 1) (hr : R.PosSemidef) :
    (U * (K * R * Kᴴ) * Uᴴ).PosSemidef ∧
      (U * (K * R * Kᴴ) * Uᴴ).trace = (K * R * Kᴴ).trace := by
  refine ⟨(hr.mul_mul_conjTranspose_same K).mul_mul_conjTranspose_same U, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]

end QuantumCommon
