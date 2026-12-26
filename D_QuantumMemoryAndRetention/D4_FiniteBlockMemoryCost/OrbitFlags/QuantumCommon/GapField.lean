import QuantumCommon.GapDirichlet
import QuantumCommon.GapGrid

/-! A nonnegative aggregate on a rotated grid. -/
noncomputable section
namespace QuantumCommon

variable {I J : Type} [Fintype I]

def gapField (N pN q U : ℕ) (p : J → I → ℝ) (x : I → ℝ)
    (τ : ℝ) (j : J) (b : Fin U) (a : Fin q) : ℝ :=
  ∑ i, p j i * gapSmooth N pN (gridArg U b + gridArg q a - τ * x i)

theorem gap_field_nonneg {N pN q U : ℕ} {p : J → I → ℝ}
    (hp : ∀ j i, 0 ≤ p j i) (x : I → ℝ) (τ : ℝ) (j : J) (b : Fin U) (a : Fin q) :
    0 ≤ gapField N pN q U p x τ j b a := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp j i)
    (pow_nonneg (norm_nonneg _) _)

end QuantumCommon
