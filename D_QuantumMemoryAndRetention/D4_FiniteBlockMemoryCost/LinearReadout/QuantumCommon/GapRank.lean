import QuantumCommon.GapMoment

/-! A bound on the number of positive directions in a branch decomposition. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {I B E H : Type} [Fintype I] [Fintype B] [DecidableEq B]
    [Fintype E] [Fintype H] {V : Matrix E B ℂ} {L : Matrix B E ℂ}
    {K : Matrix E H ℂ} {u : I → H → ℂ} {w : I → ℝ} {p : B → ℝ}

/-- A branch of rank at most k has at most k independent directions
with strictly positive weight, including the case of the zero branch. -/
theorem moment_rank_bound (hl : L * V = 1) (hp : ∀ b, 0 < p b)
    (hm : ∑ i, (w i : ℂ) • vecProj (K *ᵥ u i) = ∑ b, (p b : ℂ) • vecProj (Vᵀ b)) :
    Fintype.card B ≤ K.rank := by
  let A := ∑ i, (w i : ℂ) • vecProj (u i)
  let D := diagonal (fun b => (p b : ℂ))
  let R := diagonal (fun b => (p b : ℂ)⁻¹)
  have hinv : D * R = 1 := by
    unfold D R
    rw [diagonal_mul_diagonal]
    have h (b) : (p b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp b).ne'
    simp [h]
  have he : K * A * Kᴴ = V * D * Vᴴ := by
    calc
      _ = ∑ i, (w i : ℂ) • vecProj (K *ᵥ u i) := by
        simp only [A, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
          vecProj, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
      _ = _ := hm
      _ = _ := by
        ext i j
        rw [Matrix.mul_apply]
        simp only [D, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecProj_apply,
          transpose_apply, Matrix.mul_diagonal, conjTranspose_apply]
        exact Finset.sum_congr rfl fun _ _ => by ring
  have hl' : Vᴴ * Lᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hl, conjTranspose_one]
  have ht : L * (K * A * Kᴴ) * Lᴴ * R = 1 := by
    rw [he, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L, hl, Matrix.one_mul,
      Matrix.mul_assoc D, hl', Matrix.mul_one, hinv]
  calc
    Fintype.card B = (1 : Matrix B B ℂ).rank := Matrix.rank_one.symm
    _ = (L * (K * A * Kᴴ) * Lᴴ * R).rank := by rw [ht]
    _ ≤ (L * (K * A * Kᴴ) * Lᴴ).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (L * (K * A * Kᴴ)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (K * A * Kᴴ).rank := Matrix.rank_mul_le_right _ _
    _ ≤ (K * A).rank := Matrix.rank_mul_le_left _ _
    _ ≤ K.rank := Matrix.rank_mul_le_left _ _

end QuantumCommon
