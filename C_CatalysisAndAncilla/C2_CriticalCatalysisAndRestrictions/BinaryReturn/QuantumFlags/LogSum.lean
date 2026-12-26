import QuantumFlags.FiniteTest

/-! Finite log-sum and rescaling identities with zero coordinates. -/
namespace QuantumFlags
variable {J : Type*} [Fintype J]

theorem log_sum (x y : J → ℝ) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hs : ∀ j, y j = 0 → x j = 0) :
    (∑ j, x j) * Real.log ((∑ j, x j) / (∑ j, y j)) ≤ ∑ j, x j * Real.log (x j / y j) := by
  by_cases ht : ∀ j, x j = 0
  · simp [ht]
  obtain ⟨i, hi⟩ := not_forall.mp ht
  have xp : 0 < ∑ j, x j := Finset.sum_pos' (fun j _ => hx j)
    ⟨i, Finset.mem_univ _, (hx i).lt_of_ne (Ne.symm hi)⟩
  have yp : 0 < ∑ j, y j := Finset.sum_pos' (fun j _ => hy j)
    ⟨i, Finset.mem_univ _, (hy i).lt_of_ne (Ne.symm (mt (hs i) hi))⟩
  let z := (∑ j, x j) / (∑ j, y j)
  have hz : 0 < z := div_pos xp yp
  have row (j : J) : x j * Real.log z ≤
      x j * Real.log (x j / y j) + (y j * z - x j) := by
    rcases (hx j).eq_or_lt with h | h
    · simpa [← h] using mul_nonneg (hy j) hz.le
    have hj := (hy j).lt_of_ne (Ne.symm (mt (hs j) h.ne'))
    have he := Real.log_le_sub_one_of_pos (div_pos (mul_pos hj hz) h)
    rw [Real.log_div (mul_pos hj hz).ne' h.ne', Real.log_mul hj.ne' hz.ne'] at he
    have hm := mul_le_mul_of_nonneg_left he h.le
    rw [mul_sub _ (y j * z / x j) 1, mul_div_cancel₀ _ h.ne'] at hm
    rw [Real.log_div h.ne' hj.ne']
    linarith only [hm]
  have clear : (∑ j, (y j * z - x j)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, show (∑ j, y j) * z = ∑ j, x j from
      mul_div_cancel₀ _ yp.ne', sub_self]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => row j)
  rw [← Finset.sum_mul, Finset.sum_add_distrib, clear, add_zero] at h
  exact h

theorem weighted_entropy (x y : J → ℝ) (sx : ∑ j, x j = 1)
    (hs : ∀ j, y j = 0 → x j = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    entropy (fun i => a*x i) (fun i => b*y i) = a*entropy x y + a*Real.log (a/b) := by
  have row (i : J) : a*x i * Real.log (a*x i / (b*y i)) =
      a*(x i * Real.log (x i / y i)) + (a*Real.log (a/b))*x i := by
    by_cases hi : x i = 0
    · simp [hi]
    have hj := mt (hs i) hi
    rw [← div_mul_div_comm, Real.log_mul (div_ne_zero ha.ne' hb.ne') (div_ne_zero hi hj)]
    ring
  unfold entropy
  simp_rw [row]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sx, mul_one]

end QuantumFlags
