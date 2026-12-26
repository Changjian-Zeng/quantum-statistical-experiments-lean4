import QuantumSpectral.Potential
import QuantumSpectral.Margin

namespace QuantumSpectral
open Filter Set
variable {I : Type} [Fintype I]

/-- A quadratic penalty on the slope gives a uniform subsolution
for the recursion of overlaps. -/
theorem potential_growth (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (big : ∀ t ∈ Icc (0 : ℝ) 1, 1 < moment x y t) :
    ∃ c : ℝ, 1 < c ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) (a b : ℝ),
        c^n * Real.exp (potential K a b) ≤ mass x y n (Real.exp a) (Real.exp b) := by
  obtain ⟨K,hk,c,hc,h⟩ := margin x y big
  have cp : 0 < c := zero_lt_one.trans hc
  refine ⟨c,hc,K,hk,?_⟩
  intro n
  induction n with
  | zero =>
    intro a b
    rw [pow_zero,one_mul,mass]
    have hp := potential_le K a b hk
    exact le_min (Real.exp_le_exp.mpr (hp.trans (min_le_left _ _)))
      (Real.exp_le_exp.mpr (hp.trans (min_le_right _ _)))
  | succ n ih =>
    intro a b
    obtain ⟨t,ht,step⟩ := potential_step K a b hk
    rw [mass,pow_succ, mul_right_comm]
    apply (mul_le_mul_of_nonneg_left (h t ht)
      (show 0 ≤ c^n * Real.exp (potential K a b) by positivity)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases z : 0 < x i ∧ 0 < y i
    · simp only [atomValue, z, and_self, ↓reduceIte]
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have k := ih (a+Real.log (x i)) (b+Real.log (y i))
      rw [Real.exp_add,Real.exp_add,Real.exp_log z.1,Real.exp_log z.2] at k
      apply le_trans _ k
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg cp.le _)
      rw [Real.exp_le_exp]
      linarith only [step (Real.log (x i)) (Real.log (y i))]
    · simp only [atomValue, z, ↓reduceIte, zero_mul, mul_zero]
      exact mass_nonnegative hx hy _ (mul_nonneg (Real.exp_pos _).le (hx _))
        (mul_nonneg (Real.exp_pos _).le (hy _))

theorem bounded_moment (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (low : ∃ᶠ n in atTop, mass x y n 1 1 ≤ 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, moment x y t ≤ 1 := by
  by_contra! big
  obtain ⟨c,hc,K,_,h⟩ := potential_growth x y hx hy big
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / Real.exp (potential K 0 0)) hc
  obtain ⟨n,hn,lo⟩ := frequently_atTop.mp low k
  have high : 1 < c^n * Real.exp (potential K 0 0) := (div_lt_iff₀ (Real.exp_pos _)).mp
    (hk.trans_le (pow_le_pow_right₀ hc.le hn))
  have e := h n 0 0
  rw [Real.exp_zero] at e
  exact (high.trans_le (e.trans lo)).false

end QuantumSpectral
