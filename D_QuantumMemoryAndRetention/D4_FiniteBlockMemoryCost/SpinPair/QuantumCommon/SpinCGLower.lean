import QuantumCommon.SpinCGUpper
import QuantumCommon.SpinCGPair

namespace QuantumCommon

open Matrix BlockDiagMemory
open scoped Kronecker

private theorem spin_cg_lower_entry (n : ℕ) (a : Fin 2) (m : Fin (n+2)) (j : Fin (n+1)) :
    (spinCGW n * spinCGT n) (a,m) j =
      ∑ b : Fin 2, (Real.sqrt (n.choose j) : ℂ) *
        ((if m.val = j.val + b.val then (((Real.sqrt ((n+1).choose m))⁻¹ : ℝ) : ℂ)
          else 0) * spinCGSign a b) := by
  rw [spin_cg_w_apply, ← (spinCGWord n).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [spin_cg_t_apply]
  calc
    _ = ∑ x, spinLift n x j * (spinLift (n+1) (spinCGWord n (b,x)) m * spinCGSign a b) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      apply spin_cg_lift_sum
      intro x hx
      simp only [spinLift, Matrix.of_apply, spin_cg_count, hx]

private theorem spin_cg_scale (n k : ℕ) :
    Real.sqrt (((n+1 : ℕ) : ℝ) / ((n+2 : ℕ) : ℝ)) *
      Real.sqrt ((k : ℝ) / ((n+1 : ℕ) : ℝ)) =
    Real.sqrt ((k : ℝ) / ((n+2 : ℕ) : ℝ)) := by
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

theorem spin_cg_lower (n : ℕ) :
    (Real.sqrt (((n+1 : ℕ) : ℝ) / ((n+2 : ℕ) : ℝ)) : ℂ) • (spinCGW n * spinCGT n) =
      spinCGK n := by
  ext ⟨a,m⟩ j
  rw [Matrix.smul_apply, smul_eq_mul, spin_cg_lower_entry, Fin.sum_univ_two]
  have hj := Nat.le_of_lt_succ j.isLt
  rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
  · rw [spin_cg_k_zero]
    simp only [spinCGSign, Fin.val_one, zero_ne_one, ite_true, ite_false, mul_zero,
      zero_add, mul_one]
    by_cases h : j.val + 1 = m.val
    · rw [ite_eq_left h.symm, ite_eq_left h, ← h, ← Complex.ofReal_mul, ← div_eq_mul_inv,
        spin_choose_right _ _ hj, ← Complex.ofReal_mul, spin_cg_scale]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero, mul_zero]
  · rw [spin_cg_k_one]
    simp only [spinCGSign, Fin.val_zero, one_ne_zero, ite_true, ite_false,
      mul_zero, add_zero, mul_one, mul_neg]
    by_cases h : j.val = m.val
    · rw [ite_eq_left h.symm, ite_eq_left h, ← h, ← Complex.ofReal_mul, ← div_eq_mul_inv,
        spin_choose_left _ _ hj, ← Complex.ofReal_mul, spin_cg_scale]
    · simp [h, Ne.symm h]

theorem spin_cg_k_action (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (N : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (ha : Aᴴ = A) (hm : Mᴴ = M)
    (hl : tensorPowerMat A (n+1) * spinLift (n+1) = spinLift (n+1) * M)
    (hr : tensorPowerMat A n * spinLift n = spinLift n * N) :
    (A ⊗ₖ M) * spinCGK n = spinCGK n * (A.det • N) := by
  rw [← spin_cg_lower, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
    spin_cg_w n A M ha hm hl, Matrix.mul_assoc, spin_cg_t n A N hr, Matrix.mul_assoc]

end QuantumCommon
