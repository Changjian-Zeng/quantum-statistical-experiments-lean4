import QuantumCommon.SpinBivariate

namespace QuantumCommon

open Matrix

private theorem spin_entry_product (c s : ℝ) (h i k j : ℕ) :
    spinEntry c s h i j * spinEntry c s h k j =
      (h.choose j : ℝ) * (spinCoeff c s h j i * spinCoeff c s h j k) /
        (Real.sqrt (h.choose i) * Real.sqrt (h.choose k)) := by
  have hj : 0 ≤ (h.choose j : ℝ) := Nat.cast_nonneg _
  unfold spinEntry
  rw [Real.sqrt_div hj, Real.sqrt_div hj]
  calc
    _ = (Real.sqrt (h.choose j)) ^ 2 * (spinCoeff c s h j i * spinCoeff c s h j k) /
        (Real.sqrt (h.choose i) * Real.sqrt (h.choose k)) := by ring
    _ = _ := by rw [Real.sq_sqrt hj]

theorem spin_entry_gram {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (h : ℕ)
    (i k : Fin (h + 1)) :
    ∑ j : Fin (h + 1), spinEntry c s h i j * spinEntry c s h k j =
      if i = k then (1 : ℝ) else 0 := by
  have hi : (i : ℕ) ≤ h := Nat.le_of_lt_succ i.isLt
  rw [Fin.sum_univ_eq_sum_range (fun j => spinEntry c s h i j * spinEntry c s h k j)]
  simp_rw [spin_entry_product]
  rw [← Finset.sum_div, spin_gram hu hi]
  by_cases hik : i = k
  · subst k
    have hp : 0 < (h.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
    rw [ite_eq_left rfl, ite_eq_left rfl, ← sq, Real.sq_sqrt hp.le, div_self hp.ne']
  · rw [ite_eq_right (show k.val ≠ i.val from fun he => hik (Fin.ext he.symm)),
      ite_eq_right hik, zero_div]

theorem spin_unitary_rows {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (h : ℕ) :
    spinMatrix c s h * (spinMatrix c s h)ᴴ = 1 := by
  ext i k
  have hsum := congrArg (fun x : ℝ => (x : ℂ)) (spin_entry_gram hu h i k)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, spinMatrix, Matrix.of_apply,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul,
    Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using hsum

theorem spin_unitary {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (h : ℕ) :
    (spinMatrix c s h)ᴴ * spinMatrix c s h = 1 :=
  mul_eq_one_comm.mp (spin_unitary_rows hu h)

end QuantumCommon
