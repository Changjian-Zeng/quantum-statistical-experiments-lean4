import QuantumSpectral.PhaseExampleGrid

/-! Adjacent products of the sine vector telescope at the two endpoints. -/
namespace QuantumSpectral
open Finset Real

theorem sine_coefficients (n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ → ℝ, c n = 0 ∧ 0 < ∑ j ∈ range n, (c j)^2 ∧
      (∑ j ∈ range n, c j * c (j+1)) =
        cos (π / (↑(n+1):ℝ)) * ∑ j ∈ range n, (c j)^2 := by
  let h := π / (↑(n+1):ℝ)
  let s (j : ℕ) := sin (j*h)
  have low : s 0 = 0 := by simp [s]
  have high : s (n+1) = 0 := by
    unfold s h
    rw [mul_div_cancel₀ _ (by positivity : (↑(n+1):ℝ) ≠ 0), sin_pi]
  have first : 0 < s 1 := by
    have gt : 1 < (↑(n+1):ℝ) := by exact_mod_cast (show 1 < n+1 by omega)
    have lt : h < π := div_lt_self pi_pos gt
    simpa [s] using sin_pos_of_pos_of_lt_pi (by unfold h; positivity : 0 < h) lt
  let c (j : ℕ) := s (j+1)
  refine ⟨c, high, ?_, ?_⟩
  · exact sum_pos' (fun i _ => sq_nonneg _) ⟨0, mem_range.mpr hn, pow_pos first 2⟩
  let v (j : ℕ) := s j * s (j+1)
  have recurrence (j : ℕ) : s (j+2) + s j = 2 * cos h * s (j+1) := by
    have a : ((↑(j+2) : ℝ)*h) = (↑(j+1) : ℝ)*h + h := by push_cast; ring
    have b : ((j:ℝ)*h) = (↑(j+1) : ℝ)*h - h := by push_cast; ring
    unfold s
    rw [a,b,sin_add,sin_sub]
    ring
  have local_eq (j : ℕ) : 2*(c j * c (j+1)) =
      2*cos h*(c j)^2 + (v (j+1)-v j) := by
    unfold c v
    linarith only [congrArg (fun t => t * s (j+1)) (recurrence j)]
  have total := sum_congr (s₁ := range n) rfl (fun j _ => local_eq j)
  rw [sum_add_distrib, sum_range_sub, ← Finset.mul_sum, ← Finset.mul_sum] at total
  have a : v n = 0 := by simp [v, high]
  have b : v 0 = 0 := by simp [v, low]
  rw [a,b] at total
  change _ = cos h * _
  linarith only [total]

end QuantumSpectral
