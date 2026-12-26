import QuantumCommon.SpinLift

namespace QuantumCommon

open Matrix BlockDiagMemory

theorem spin_tensor_layer (c s : ℝ) {h : ℕ} (i : Fin (h + 1)) (y : Fin h → Fin 2) :
    ((spinLift h)ᴴ * tensorPowerMat (spinBits c s) h) i y =
      (((Real.sqrt (h.choose i))⁻¹ * spinCoeff c s h (spinCount y) i : ℝ) : ℂ) := by
  rw [spin_lift_left, Complex.ofReal_mul, ← spin_word_poly]
  simp only [tensorPowerMat_apply, spinBits, Matrix.of_apply, Complex.ofReal_sum,
    apply_ite Complex.ofReal, Complex.ofReal_prod, Complex.ofReal_zero]

theorem spin_tensor (c s : ℝ) (h : ℕ) :
    (spinLift h)ᴴ * tensorPowerMat (spinBits c s) h * spinLift h = spinMatrix c s h := by
  ext i j
  rw [spin_lift_right _ _ _ (((Real.sqrt (h.choose i))⁻¹ * spinCoeff c s h j i : ℝ) : ℂ)]
  · rw [← Complex.ofReal_mul, spinMatrix, Matrix.of_apply, spinEntry,
      Real.sqrt_div (Nat.cast_nonneg _)]
    congr 1
    ring
  · intro y hy
    rw [spin_tensor_layer, ← hy]

theorem spin_bits_self (c s : ℝ) (h : ℕ) :
    (tensorPowerMat (spinBits c s) h)ᴴ = tensorPowerMat (spinBits c s) h := by
  ext x y
  rw [Matrix.conjTranspose_apply, tensorPowerMat_apply, tensorPowerMat_apply,
    Complex.star_def, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [spinBits, Matrix.of_apply, Complex.conj_ofReal, spinBit]
  split_ifs <;> rfl

theorem spin_matrix_self (c s : ℝ) (h : ℕ) :
    (spinMatrix c s h)ᴴ = spinMatrix c s h := by
  rw [← spin_tensor, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, spin_bits_self, Matrix.mul_assoc]

theorem spin_entry_symm (c s : ℝ) {h i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) :
    spinEntry c s h i j = spinEntry c s h j i := by
  have he := congrArg
    (fun A : Matrix (Fin (h+1)) (Fin (h+1)) ℂ =>
      A ⟨j, Nat.lt_succ_of_le hj⟩ ⟨i, Nat.lt_succ_of_le hi⟩) (spin_matrix_self c s h)
  simpa only [Matrix.conjTranspose_apply, spinMatrix, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_inj] using he

end QuantumCommon
