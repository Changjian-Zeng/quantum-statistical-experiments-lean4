import QuantumCommon.SpinCGTensor
import QuantumCommon.SpinCGData
import QuantumCommon.EnergyChoose

namespace QuantumCommon

open Matrix BlockDiagMemory
open scoped Kronecker

theorem spin_cg_lift_sum {h : ℕ} (i : Fin (h+1)) (f : (Fin h → Fin 2) → ℂ) (z : ℂ)
    (hf : ∀ y, i.val = spinCount y → f y = z) :
    ∑ y, spinLift h y i * f y = (Real.sqrt (h.choose i) : ℂ) * z := by
  have he := spin_lift_right (Matrix.of fun (_ : Unit) y => f y) () i z hf
  rw [Matrix.mul_apply, mul_comm z] at he
  rw [← he]
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

theorem spin_cg_w_apply {n : ℕ} {I : Type} (L : Matrix (Fin 2 × (Fin (n+1) → Fin 2)) I ℂ)
    (a : Fin 2) (m : Fin (n+2)) (j : I) :
    (spinCGW n * L) (a,m) j = ∑ y, spinLift (n+1) y m * L (a,y) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro y _
    by_cases he : m.val = spinCount y <;> simp [spinCGW, spinLift, he]
  · intro b _ hb
    simp [spinCGW, Ne.symm hb]
  · simp

theorem spin_cg_upper (n : ℕ) : spinCGW n * spinCGS n = spinCGJ n := by
  ext ⟨a,m⟩ j
  rw [spin_cg_w_apply, spin_cg_lift_sum _ _
    (if j.val = m.val + a.val then (((Real.sqrt ((n+2).choose j))⁻¹ : ℝ) : ℂ) else 0)]
  · have hm := Nat.le_of_lt_succ m.isLt
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
    · rw [spin_cg_j_zero]
      simp only [Fin.val_zero, Nat.add_zero]
      split
      next h =>
        rw [h, ← Complex.ofReal_mul, ← div_eq_mul_inv, spin_choose_left _ _ hm]
      next => rw [mul_zero]
    · rw [spin_cg_j_one]
      simp only [Fin.val_one]
      split
      next h =>
        rw [h, ← Complex.ofReal_mul, ← div_eq_mul_inv, spin_choose_right _ _ hm]
      next => rw [mul_zero]
  · intro y hy
    simp only [spinCGS, Matrix.submatrix_apply, spinLift, Matrix.of_apply, id_eq,
      spin_cg_count, hy]

theorem spin_cg_j_action (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (N : Matrix (Fin (n+3)) (Fin (n+3)) ℂ)
    (ha : Aᴴ = A) (hm : Mᴴ = M)
    (hl : tensorPowerMat A (n+1) * spinLift (n+1) = spinLift (n+1) * M)
    (hr : tensorPowerMat A (n+2) * spinLift (n+2) = spinLift (n+2) * N) :
    (A ⊗ₖ M) * spinCGJ n = spinCGJ n * N := by
  rw [← spin_cg_upper, ← Matrix.mul_assoc, spin_cg_w n A M ha hm hl, Matrix.mul_assoc,
    spin_cg_s n A N hr, Matrix.mul_assoc]

end QuantumCommon
