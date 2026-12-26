import QuantumCommon.CarryTrace

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real

theorem gap_square {B : Type} (S : Finset B) (a : B → ℝ) (v : B → ℂ) :
    ‖∑ r ∈ S, v r‖ ^ 2 ≤ (∑ r ∈ S, exp (-a r)) *
      ∑ r ∈ S, exp (a r) * ‖v r‖ ^ 2 := by
  have f (r : B) : exp (-a r / 2) * (exp (a r / 2) * ‖v r‖) = ‖v r‖ := by
    rw [← mul_assoc, ← Real.exp_add, show -a r / 2 + a r / 2 = 0 by ring,
      Real.exp_zero,one_mul]
  have g (x : ℝ) : exp (x/2)^2 = exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  have h := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun r => exp (-a r/2)) (fun r => exp (a r/2) * ‖v r‖)
  simp only [f, mul_pow, g] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S v) 2).trans h

theorem gap_vector {B E : Type} [Fintype E]
    (S : Finset B) (a : B → ℝ) (v : B → E → ℂ) (U : ℝ)
    (hu : ∑ r ∈ S, exp (-a r) ≤ U) :
    ∑ j, ‖∑ r ∈ S, v r j‖ ^ 2 ≤
      U * ∑ r ∈ S, exp (a r) * ∑ j, ‖v r j‖ ^ 2 := by
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  have hv := gap_square S a (fun r => v r j)
  have hs : 0 ≤ ∑ r ∈ S, exp (a r) * ‖v r j‖ ^ 2 := by positivity
  have h := hv.trans (mul_le_mul_of_nonneg_right hu hs)
  simpa only [Finset.mul_sum] using h

end QuantumCommon
