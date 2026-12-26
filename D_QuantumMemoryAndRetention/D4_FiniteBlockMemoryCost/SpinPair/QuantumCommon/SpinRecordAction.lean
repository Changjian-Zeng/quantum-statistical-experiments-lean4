import QuantumCommon.SpinRecord

/-! Intertwining the compressed experiment and the coordinates of a single branch. -/
namespace QuantumCommon
open Matrix

theorem spin_diag_det (p : ℝ) : (spinDiag p 1).det = (((1-p)*p : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [spinDiag]

theorem spin_diag_weight (p : ℝ) (n b h k : ℕ) (hn : h + 2*b = n) (hk : k ≤ h) :
    (spinWeight p n b k : ℂ) = (spinMult n b : ℂ) *
      ((spinDiag p 1).det ^ b * (((1-p)^(h-k) * p^k : ℝ) : ℂ)) := by
  have hb : 2*b ≤ n := by omega
  rw [spin_diag_det, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_inj, spinWeight, ← spin_mult_real n b hb,
    show n-b-k = b+(h-k) by omega, pow_add, pow_add, mul_pow]
  ring

variable {n : ℕ} (F : SpinForest n) (i : F.I)

theorem spin_record_place (p : ℝ) :
    spinRecord p n * spinPlace F i = spinPlace F i *
      ((spinMult n (F.z i) : ℂ) • (((spinDiag p 1).det ^ F.z i) • spinDiag p (F.d i))) := by
  rw [Matrix.mul_smul, Matrix.mul_smul]
  ext x k
  rw [spinRecord, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, spinDiag, spinDiag, Matrix.mul_diagonal, spin_place_apply]
  by_cases he : x = spinSlot F i k
  · rw [ite_eq_left he, mul_one, one_mul, he]
    exact spin_diag_weight p n (F.z i) (F.d i) k.val (F.size i) (Nat.le_of_lt_succ k.isLt)
  · rw [ite_eq_right he, mul_zero, zero_mul, mul_zero, mul_zero]

theorem spin_turn_place (c s : ℝ) :
    spinTurn c s n * spinPlace F i = spinPlace F i * spinMatrix c s (F.d i) := by
  ext x k
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (spinSlot F i k) (Finset.mem_univ _)]
  · rw [spin_place_apply, ite_eq_left rfl, mul_one, Matrix.mul_apply]
    by_cases he : F.z i = x.1.val
    · obtain ⟨j, rfl⟩ := spin_slot_range F i x he
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · rw [spin_place_apply, ite_eq_left rfl, one_mul]
        unfold spinTurn spinSlot
        rw [Matrix.blockDiagonal'_apply_eq]
        change (spinEntry c s (n-2*F.z i) j.val k.val : ℂ) =
          (spinEntry c s (F.d i) j.val k.val : ℂ)
        rw [show n-2*F.z i = F.d i by have := F.size i; omega]
      · intro l _ hl
        rw [spin_place_apply, ite_eq_right (show spinSlot F i j ≠ spinSlot F i l from
          fun h => hl (spin_slot_injective F i h.symm)), zero_mul]
    · rw [Finset.sum_eq_zero]
      · exact Matrix.blockDiagonal'_apply_ne _ _ _ (fun h => he (congrArg Fin.val h.symm))
      · intro l _
        rw [spin_place_apply, ite_eq_right (show x ≠ spinSlot F i l from fun h =>
          he (congrArg (fun y : spinSpace n => y.1.val) h.symm)), zero_mul]
  · intro y _ hy
    rw [spin_place_apply, ite_eq_right hy, mul_zero]

end QuantumCommon
