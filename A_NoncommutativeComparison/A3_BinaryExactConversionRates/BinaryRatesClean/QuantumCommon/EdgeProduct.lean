import QuantumCommon.SharedWeight

/-! Tensor products multiply the common-support pressures at a fixed
parameter. The likelihood ratios only multiply on the surviving support. -/
noncomputable section
namespace QuantumCommon
variable {I J : Type}

def pairLetters (a : I → ℝ) (b : J → ℝ) (ij : I × J) := a ij.1 * b ij.2

private theorem edge_positive {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < x*y ↔ 0 < x ∧ 0 < y := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  rcases hy.eq_or_lt with g | g
  · simp [← g]
  exact iff_of_true (mul_pos h g) ⟨h,g⟩

theorem edge_product [Fintype I] [Fintype J] (u : I → ℝ) (u' : J → ℝ)
    {a b : I → ℝ} {a' b' : J → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha' : ∀ j, 0 ≤ a' j) (hb' : ∀ j, 0 ≤ b' j) (s : ℝ) :
    pressure (sharedWeight (pairLetters u u') (pairLetters a a') (pairLetters b b'))
      (sharedRatio (pairLetters a a') (pairLetters b b')) s =
      pressure (sharedWeight u a b) (sharedRatio a b) s *
      pressure (sharedWeight u' a' b') (sharedRatio a' b') s := by
  unfold pressure
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : 0 < a i * a' j ∧ 0 < b i * b' j ↔
      (0 < a i ∧ 0 < b i) ∧ (0 < a' j ∧ 0 < b' j) := by
    rw [edge_positive (ha i) (ha' j), edge_positive (hb i) (hb' j)]
    tauto
  simp only [sharedWeight, sharedRatio, pairLetters, h]
  by_cases hi : 0 < a i ∧ 0 < b i
  · by_cases hj : 0 < a' j ∧ 0 < b' j
    · simp only [ite_eq_left (And.intro hi hj), ite_eq_left hi, ite_eq_left hj]
      rw [mul_div_mul_comm, Real.log_mul (div_pos hi.2 hi.1).ne' (div_pos hj.2 hj.1).ne',
        mul_add, Real.exp_add]
      ring
    · simp [hj]
  · simp [hi]

end QuantumCommon
