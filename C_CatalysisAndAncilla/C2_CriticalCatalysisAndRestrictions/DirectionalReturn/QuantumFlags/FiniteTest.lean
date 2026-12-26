import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace QuantumFlags
variable {I : Type*} [Fintype I]

def entropy (u v : I → ℝ) : ℝ := ∑ i, u i * Real.log (u i / v i)

def score (u v z : I → ℝ) : ℝ :=
  ∑ i, (u i * Real.log (z i) - v i * (z i - 1))

theorem entropy_test (u v z : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 < v i)
    (hz : ∀ i, 0 < z i) (su : ∑ i, u i = 1) (sv : ∑ i, v i = 1) :
    score u v z ≤ entropy u v := by
  have core (i : I) : u i * Real.log (z i) - v i * (z i - 1) ≤
      u i * Real.log (u i / v i) + (v i - u i) := by
    rcases (hu i).eq_or_lt with h | h
    · rw [← h]
      nlinarith [mul_pos (hv i) (hz i)]
    have e := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hv i) (hz i)) h)
    rw [Real.log_div (mul_pos (hv i) (hz i)).ne' h.ne',
      Real.log_mul (hv i).ne' (hz i).ne'] at e
    have f := mul_le_mul_of_nonneg_left e h.le
    rw [mul_sub _ (v i * z i / u i) 1, mul_div_cancel₀ _ h.ne'] at f
    rw [Real.log_div h.ne' (hv i).ne']
    linarith
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => core i)
  have hsum : ∑ i, (v i - u i) = 0 := by rw [Finset.sum_sub_distrib,sv,su,sub_self]
  rw [Finset.sum_add_distrib, hsum, add_zero] at s
  exact s

theorem score_shift (a u v z : I → ℝ) (C e : ℝ)
    (hc : 0 ≤ C) (hz : ∀ i, |Real.log (z i)| ≤ C)
    (err : ∑ i, |a i - u i| ≤ 2 * e) :
    score u v z - 2 * C * e ≤ score a v z := by
  have row (i : I) : u i * Real.log (z i) - v i * (z i - 1) ≤
      a i * Real.log (z i) - v i * (z i - 1) + |a i - u i| * C := by
    have h := (neg_le_abs ((a i - u i) * Real.log (z i))).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _) :
        |(a i - u i) * Real.log (z i)| ≤ |a i - u i| * C)
    linarith
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at s
  unfold score
  linarith [mul_le_mul_of_nonneg_right err hc]

end QuantumFlags
