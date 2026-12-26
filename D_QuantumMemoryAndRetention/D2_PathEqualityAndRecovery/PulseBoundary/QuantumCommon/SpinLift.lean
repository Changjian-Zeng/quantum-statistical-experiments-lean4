import QuantumCommon.SpinWords

noncomputable section
namespace QuantumCommon

open Matrix

def spinLift (h : ℕ) : Matrix (Fin h → Fin 2) (Fin (h + 1)) ℂ :=
  Matrix.of fun x i => if i.val = spinCount x then ((Real.sqrt (h.choose i))⁻¹ : ℝ) else 0

theorem spin_lift_left {h : ℕ} {I : Type} (A : Matrix (Fin h → Fin 2) I ℂ)
    (i : Fin (h + 1)) (j : I) :
    ((spinLift h)ᴴ * A) i j =
      (((Real.sqrt (h.choose i))⁻¹ : ℝ) : ℂ) *
        ∑ x, (if i.val = spinCount x then A x j else 0) := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : i.val = spinCount x <;>
    simp [spinLift, hx]

theorem spin_lift_right {h : ℕ} {I : Type} (A : Matrix I (Fin h → Fin 2) ℂ)
    (i : I) (j : Fin (h + 1)) (z : ℂ)
    (he : ∀ y, j.val = spinCount y → A i y = z) :
    (A * spinLift h) i j = z * (Real.sqrt (h.choose j) : ℂ) := by
  have hj : 0 < (h.choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
  have hm : (h.choose j : ℂ) * (((Real.sqrt (h.choose j))⁻¹ : ℝ) : ℂ) =
      (Real.sqrt (h.choose j) : ℂ) := by
    have hh : (h.choose j : ℝ) * (Real.sqrt (h.choose j))⁻¹ = Real.sqrt (h.choose j) := by
      rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr hj).ne', ← sq, Real.sq_sqrt hj.le]
    exact_mod_cast hh
  rw [Matrix.mul_apply]
  calc
    _ = ∑ y, if j.val = spinCount y then z * (((Real.sqrt (h.choose j))⁻¹ : ℝ) : ℂ)
        else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : j.val = spinCount y
      · simp [spinLift, hy, he y hy]
      · simp [spinLift, hy]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, spin_count_card, nsmul_eq_mul]
      rw [← hm]
      ring

theorem spin_lift_unit (h : ℕ) : (spinLift h)ᴴ * spinLift h = 1 := by
  ext i j
  rw [Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    have hi : 0 < (h.choose i : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
    rw [spin_lift_right _ _ _ (((Real.sqrt (h.choose i))⁻¹ : ℝ) : ℂ)]
    · rw [ite_eq_left rfl, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hi).ne',
        Complex.ofReal_one]
    · intro y hy
      simp [spinLift, hy]
  · rw [spin_lift_right _ _ _ 0, zero_mul, ite_eq_right hij]
    intro y hy
    have hi : i.val ≠ spinCount y := fun he => hij (Fin.ext (he.trans hy.symm))
    simp [spinLift, hi]

end QuantumCommon
