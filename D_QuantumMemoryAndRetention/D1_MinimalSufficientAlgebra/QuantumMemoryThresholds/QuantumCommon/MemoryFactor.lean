import QuantumCommon.Core

/-! A nonzero power survives on at least one unital Kraus branch.
Pre- and post-composition by rectangular matrices cannot increase rank. -/
namespace QuantumCommon
open Matrix

theorem unital_hit {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
    {E : Matrix ι ι ℂ} {n : ℕ} (L : τ → Matrix ι ι ℂ)
    (hu : ∑ t, L t * (L t)ᴴ = 1) (hn : E^n ≠ 0) :
    ∃ t, E^n * L t ≠ 0 := by
  by_contra! hz
  apply hn
  calc
    E^n = E^n * (∑ t, L t * (L t)ᴴ) := by rw [hu,Matrix.mul_one]
    _ = 0 := by rw [Matrix.mul_sum]; simp only [← Matrix.mul_assoc,hz,Matrix.zero_mul,Finset.sum_const_zero]

theorem memory_factor_rank {α β γ δ : Type} [Fintype β] [Fintype γ] [Fintype δ]
    (A : Matrix α β ℂ) (K : Matrix β γ ℂ) (B : Matrix γ δ ℂ) :
    (A * K * B).rank ≤ K.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end QuantumCommon
