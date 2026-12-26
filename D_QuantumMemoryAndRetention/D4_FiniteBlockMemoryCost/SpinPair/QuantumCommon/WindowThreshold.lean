import QuantumCommon.QubitWindowBound

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real


theorem window_compare {N B : ℝ} (hn : 0 < N) (hb : 0 < B) :
    √(N/B) ≤ N/B^3 ↔ B^5 ≤ N := by
  rw [sqrt_le_iff, and_iff_right (show 0 ≤ N/B^3 by positivity)]
  field_simp

theorem window_large_loss {N B : ℝ} (hn : 0 ≤ N) (hb : 0 < B)
    (h : N ≤ B^5) : min (√(N/B)) (N/B^3) = N/B^3 := by
  apply min_eq_right
  rcases hn.eq_or_lt with he | hn
  · simp [← he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity)]
  field_simp
  exact h

theorem window_cubic_lower {N d k C : ℝ} (hn : 0 ≤ N)
    (hd : 1 ≤ d) (h₅ : N ≤ (1+d)^5)
    (hk : 1 ≤ k) (hC : 0 < C)
    (h : C * min (√(N/(1+d))) (N/(1+d)^3) ≤ k) :
    C/(C+8)*(1+N/d^3) ≤ k := by
  have hd' : 0 < d := by linarith
  rw [window_large_loss hn (by positivity) h₅] at h
  have h₀ : N/d^3 ≤ 8*(N/(1+d)^3) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1+d)
      (show 1+d ≤ 2*d by linarith) 3
    nlinarith only [mul_le_mul_of_nonneg_left he hn]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hk hC.le,h,mul_le_mul_of_nonneg_left h₀ hC.le]

end QuantumCommon
