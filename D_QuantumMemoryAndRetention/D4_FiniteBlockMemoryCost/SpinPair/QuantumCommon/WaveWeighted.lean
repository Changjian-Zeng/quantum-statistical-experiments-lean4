import QuantumCommon.WaveSingle

/-! A weighted estimate for a sum of real parts of complex inner products. -/
namespace QuantumCommon

variable {I F : Type} [Fintype I] [Fintype F]

theorem wave_weighted (u v : I → F → ℂ) (g : I → ℝ) {A B L : ℝ}
    (hg : ∀ i, 0 ≤ g i) (hl : 0 ≤ L)
    (ha : ∑ i, g i * waveNorm (u i)^2 ≤ A^2)
    (hb : ∑ i, g i * waveNorm (v i)^2 ≤ B^2)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ i, waveReal (u i) (v i) ≤ L * g i * (waveNorm (u i) * waveNorm (v i))) :
    ∑ i, waveReal (u i) (v i) ≤ L*A*B := by
  let f (x : I → F → ℂ) (i : I) := Real.sqrt (g i) * waveNorm (x i)
  have hf (x : I → F → ℂ) (i : I) : f x i ^ 2 = g i * waveNorm (x i)^2 := by
    unfold f
    rw [mul_pow, Real.sq_sqrt (hg i)]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f u) (f v)
  simp only [hf] at hc
  have hs : ∑ i, f u i * f v i ≤ A * B := by
    apply le_of_sq_le_sq _ (mul_nonneg hA hB)
    rw [mul_pow]
    exact hc.trans (mul_le_mul ha hb (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hg i) (sq_nonneg _)) (sq_nonneg _))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hl)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (h i).trans_eq ?_
  unfold f
  rw [mul_mul_mul_comm (Real.sqrt (g i)), ← sq, Real.sq_sqrt (hg i), mul_assoc]

end QuantumCommon
