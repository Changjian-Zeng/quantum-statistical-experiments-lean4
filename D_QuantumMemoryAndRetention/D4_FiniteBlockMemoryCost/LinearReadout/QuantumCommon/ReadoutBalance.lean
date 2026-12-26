import QuantumCommon.ReadoutSplit

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical

variable {I : Type} [Fintype I] {x y : I → ℝ} {K c : ℝ}

theorem readout_balance (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hn : ∑ i, x i = 1) (hm : ∑ i, y i = 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hk : 1/2 ≤ K)
    (h : c ≤ K * ∑ i, Real.sqrt (x i * y i)) :
    ∃ a b : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∑ i, a i) ≤ 1 ∧ (∑ i, b i) ≤ 1 ∧ (∑ i, Real.sqrt (a i * b i)) = c ∧
      (∀ i, a i ≤ 2*K^2*x i) ∧ (∀ i, b i ≤ 2*K^2*y i) := by
  let H := ∑ i, Real.sqrt (x i * y i)
  have hh : 0 ≤ H := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  let t := c/H
  have ht : 0 ≤ t := div_nonneg hc hh
  have hk' : 0 ≤ K := by linarith
  have ht' : t ≤ K := by
    rcases hh.eq_or_lt with h0 | hu
    · simpa [t,← h0] using hk'
    exact (div_le_iff₀ hu).mpr h
  have hsum : t * H = c := by
    rcases hh.eq_or_lt with h0 | hu
    · change c ≤ K * H at h
      rw [← h0,mul_zero] at h ⊢
      exact hc.antisymm h
    exact div_mul_cancel₀ _ hu.ne'
  let z := fun i => t * Real.sqrt (x i * y i)
  have hz (i) : 0 ≤ z i := mul_nonneg ht (Real.sqrt_nonneg _)
  have hs : ∑ i, z i = c := by unfold z; rw [← Finset.mul_sum]; exact hsum
  have hq (i) : 2*(z i)^2 ≤ 2*K^2*x i*y i := by
    unfold z
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hx i) (hy i)),← mul_assoc, mul_assoc _ (x i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht ht' 2) (by norm_num)) (mul_nonneg (hx i) (hy i))
  have hK : 1/2 ≤ 2*K^2 := by nlinarith
  choose a b hab using fun i => readout_split (hx i) (hy i) (hz i) hK (hq i)
  refine ⟨a,b,fun i => (hab i).1,fun i => (hab i).2.1,?_,?_,?_,
    fun i => (hab i).2.2.2.1,fun i => (hab i).2.2.2.2.1⟩
  · refine le_trans (Finset.sum_le_sum fun i _ => (hab i).2.2.2.2.2.1) ?_
    rw [Finset.sum_add_distrib,hs,← Finset.sum_div,hn]
    linarith
  · refine le_trans (Finset.sum_le_sum fun i _ => (hab i).2.2.2.2.2.2) ?_
    rw [Finset.sum_add_distrib,hs,← Finset.sum_div,hm]
    linarith
  · refine Eq.trans (Finset.sum_congr rfl ?_) hs
    intro i _
    rw [(hab i).2.2.1,Real.sqrt_sq (hz i)]

end QuantumCommon
