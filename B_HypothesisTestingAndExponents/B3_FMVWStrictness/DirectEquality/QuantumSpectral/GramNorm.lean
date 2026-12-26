import QuantumSpectral.PathSpace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The operator norm description of a family of matrix balls. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m : ℕ}

theorem gram_contraction (C : Space m) : C * Cᴴ ≤ 1 ↔ ‖C‖ ≤ 1 := by
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_self_mul_conjTranspose C).nonneg,
    ← Matrix.star_eq_conjTranspose, CStarRing.norm_self_mul_star, ← pow_two,
    sq_le_one_iff₀ (norm_nonneg _)]

def operatorBalls (S : Set (Space m)) : Set (Space m) :=
  {X | ∃ A ∈ S, ∃ C : Space m, ‖C‖ ≤ 1 ∧ X = CFC.sqrt A * C}

end QuantumSpectral
