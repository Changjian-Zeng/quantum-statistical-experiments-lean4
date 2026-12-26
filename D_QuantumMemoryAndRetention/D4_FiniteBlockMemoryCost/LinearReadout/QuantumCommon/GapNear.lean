import QuantumCommon.GapMajor

/-! A lower bound from approximation on a union of open windows. -/
namespace QuantumCommon
open scoped Classical

/-- The contribution from the complement cannot cancel the contribution
from the windows when the total weighted error is small. -/
theorem gap_near {I J : Type} [Fintype I] [Fintype J]
    {p : J → I → ℝ} {x : I → ℝ} {A H : ℝ} (C : J → Finset ℝ)
    (hp : ∀ j i, 0 ≤ p j i) (hs : ∑ j, ∑ i, p j i = 1)
    (f : J → ℝ → ℂ) (hf : ∀ j y, ‖f j y‖ ≤ A)
    (hg : ∀ j y, (∃ z ∈ C j, |y-z| < H) → ‖1 - f j y‖ ≤ 1/2)
    (hA : 1 ≤ A)
    (ht : A * (∑ j, ∑ i ∈ missed H x (fun _ => C j), p j i) ≤ 1/8) :
    1/4 ≤ ∑ j, ‖∑ i, (p j i : ℂ) * f j (x i)‖ := by
  calc
    _ ≤ 1/2 * (∑ j, ∑ i, p j i) -
        2 * A * (∑ j, ∑ i ∈ missed H x (fun _ => C j), p j i) := by
      rw [hs]
      linarith
    _ ≤ _ := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j _
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.re_sum,missed,Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      split
      · have hneg := (Complex.re_le_norm (-f j (x i))).trans
          (by rw [norm_neg]; exact hf j (x i) : ‖-f j (x i)‖ ≤ A)
        rw [Complex.neg_re] at hneg
        have hb : 1/2 - 2 * A ≤ (f j (x i)).re := by linarith
        rw [← sub_mul,mul_comm (p j i)]
        exact mul_le_mul_of_nonneg_right hb (hp j i)
      · rename_i h
        push Not at h
        have hb := (Complex.re_le_norm _).trans (hg j (x i) h)
        rw [Complex.sub_re,Complex.one_re] at hb
        rw [mul_zero,sub_zero,mul_comm (p j i)]
        exact mul_le_mul_of_nonneg_right (by linarith) (hp j i)

end QuantumCommon
