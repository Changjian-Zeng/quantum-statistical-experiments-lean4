import QuantumCommon.BandTotal

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


def bandCost (n m : ℕ) (p t ε G l : ℝ) :=
  Real.sqrt n / Real.sqrt m * (G * Real.exp (-l) / (1-p/(1-p))) +
    Real.sqrt n * Real.exp t * ε

def bandScale (n m : ℕ) (p t ε G N : ℝ) :=
  Real.exp 1 * (Real.sqrt n / Real.sqrt m * (G / (1-p/(1-p))) +
    Real.sqrt n * Real.exp (t+N) * ε)

theorem band_cost_decay {n m : ℕ} {p t ε G A N : ℝ}
    (he : 0 ≤ ε) (hA : bandScale n m p t ε G N ≤ A^2)
    (j : ℕ) (hj : (j:ℝ) ≤ N) :
    bandCost n m p t ε G j ≤ (A * Real.exp (-((j+1:ℕ):ℝ)/2))^2 := by
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show t+j ≤ t+N by linarith))
      (Real.sqrt_nonneg (n:ℝ))) he
  have hd : (Real.exp (-((j+1:ℕ):ℝ)/2))^2 = Real.exp (-((j:ℝ)+1)) := by
    rw [sq, ← Real.exp_add, Nat.cast_succ]; congr 1; ring
  rw [mul_pow,hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le)
  unfold bandCost bandScale
  rw [mul_right_comm (Real.exp 1), ← Real.exp_add, show (1:ℝ) + -((j:ℝ)+1) = -(j:ℝ) by ring]
  have hh := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-(j:ℝ))).le
  rw [show Real.sqrt n * Real.exp (t+j) * ε * Real.exp (-(j:ℝ)) =
      Real.sqrt n * Real.exp t * ε by
    rw [mul_right_comm, mul_assoc (Real.sqrt n), ← Real.exp_add, add_neg_cancel_right]] at hh
  exact (add_le_add le_rfl hh).trans (le_of_eq (by ring))

end QuantumCommon
