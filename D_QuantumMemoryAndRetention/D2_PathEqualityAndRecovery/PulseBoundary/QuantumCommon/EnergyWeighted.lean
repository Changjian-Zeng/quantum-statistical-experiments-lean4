import QuantumCommon.EnergyExact

/-! Weighted spectral tails for families of blocks, with a single additive error. -/
namespace QuantumCommon

variable {B : Type} [Fintype B] (b : B → ℕ) (S : B → Finset ℕ) (g : B → ℝ)
  {p t l A ε : ℝ} {n : ℕ}

theorem spin_scaled_tail (m : ℕ)
    (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n)
    (hb : ∀ x, 2*b x ≤ n) (hi : ∀ x, ∀ i ∈ S x, i ≤ n-2*b x)
    (ht : ∀ x, ∀ i ∈ S x, t+l ≤ spinEnergy p n (b x) + spinSlope p * (i : ℝ))
    (hg : ∀ x, 0 ≤ g x) (hgA : ∑ x, g x ≤ A) :
    Real.sqrt m * Real.exp t *
      ((∑ x, g x * ∑ i ∈ S x, spinWeight p n (b x) i) + ε) ≤
      Real.sqrt m / Real.sqrt n * (A * Real.exp (-l) / (1-p/(1-p))) +
        Real.sqrt m * Real.exp t * ε := by
  have hd : 0 < 1-p/(1-p) :=
    sub_pos.mpr ((div_lt_one (by linarith : 0 < 1-p)).mpr (by linarith))
  let r := Real.exp (-(t+l)) / (Real.sqrt n * (1-p/(1-p)))
  have hr : 0 ≤ r := div_nonneg (Real.exp_pos _).le
    (mul_nonneg (Real.sqrt_nonneg _) hd.le)
  have hs : (∑ x, g x * ∑ i ∈ S x, spinWeight p n (b x) i) ≤ A * r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hgA hr)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (spin_exact_tail _ hp hq hn (hb x) (hi x) (ht x)) (hg x)
  rw [mul_add]
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_) le_rfl
  have he : Real.exp t * Real.exp (-(t+l)) = Real.exp (-l) := by
    rw [← Real.exp_add, show t + -(t+l) = -l by ring]
  unfold r
  rw [← he, ← div_div]
  exact le_of_eq (by ring)

theorem spin_weighted_tail
    (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n)
    (hb : ∀ x, 2*b x ≤ n) (hi : ∀ x, ∀ i ∈ S x, i ≤ n-2*b x)
    (ht : ∀ x, ∀ i ∈ S x, t+l ≤ spinEnergy p n (b x) + spinSlope p * (i : ℝ))
    (hg : ∀ x, 0 ≤ g x) (hgA : ∑ x, g x ≤ A) :
    Real.sqrt n * Real.exp t *
      ((∑ x, g x * ∑ i ∈ S x, spinWeight p n (b x) i) + ε) ≤
      A * Real.exp (-l) / (1-p/(1-p)) + Real.sqrt n * Real.exp t * ε := by
  have h := spin_scaled_tail b S g (ε := ε) n hp hq hn hb hi ht hg hgA
  rwa [div_self (by positivity : Real.sqrt n ≠ 0), one_mul] at h

end QuantumCommon
