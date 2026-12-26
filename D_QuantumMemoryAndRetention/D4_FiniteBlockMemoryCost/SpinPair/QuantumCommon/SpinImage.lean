import QuantumCommon.SpinSym
import QuantumCommon.SpinRecordAction

noncomputable section
namespace QuantumCommon

open Matrix

def spinImage (A : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    Matrix (spinSpace n) (spinSpace n) ℂ :=
  blockDiagonal' fun b : Fin (n/2 + 1) =>
    (spinMult n b.val : ℂ) • ((A.det ^ b.val) • spinSym A (n - 2*b.val))

def spinAction (W : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    Matrix (spinSpace n) (spinSpace n) ℂ :=
  blockDiagonal' fun b : Fin (n/2 + 1) => spinSym W (n - 2*b.val)

private theorem spin_size_cast (D : ∀ h : ℕ, Matrix (Fin (h+1)) (Fin (h+1)) ℂ)
    {h d : ℕ} (hd : d = h) (j k : Fin (h+1))
    (hj : j.val < d+1) (hk : k.val < d+1) :
    D d ⟨j.val,hj⟩ ⟨k.val,hk⟩ = D h j k := by
  subst d
  rfl

theorem spin_block_place {n : ℕ} (F : SpinForest n) (i : F.I)
    (D : ℕ → ∀ h : ℕ, Matrix (Fin (h+1)) (Fin (h+1)) ℂ) :
    (blockDiagonal' fun b : Fin (n/2+1) => D b.val (n - 2*b.val)) * spinPlace F i =
      spinPlace F i * D (F.z i) (F.d i) := by
  ext x k
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (spinSlot F i k) (Finset.mem_univ _)]
  · rw [spin_place_apply, ite_eq_left rfl, mul_one, Matrix.mul_apply]
    by_cases he : F.z i = x.1.val
    · obtain ⟨j, rfl⟩ := spin_slot_range F i x he
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · rw [spin_place_apply, ite_eq_left rfl, one_mul]
        unfold spinSlot
        rw [Matrix.blockDiagonal'_apply_eq]
        exact spin_size_cast (D (F.z i)) (show n-2*F.z i = F.d i by have := F.size i; omega) j k _ _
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

theorem spin_image_place {n : ℕ} (F : SpinForest n) (i : F.I) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    spinImage A n * spinPlace F i = spinPlace F i *
      ((spinMult n (F.z i) : ℂ) • ((A.det ^ F.z i) • spinSym A (F.d i))) :=
  spin_block_place F i (fun b h => (spinMult n b : ℂ) • ((A.det ^ b) • spinSym A h))

theorem spin_action_place {n : ℕ} (F : SpinForest n) (i : F.I) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    spinAction W n * spinPlace F i = spinPlace F i * spinSym W (F.d i) :=
  spin_block_place F i (fun _ => spinSym W)

theorem spin_sym_diag (p : ℝ) (h : ℕ) : spinSym (spinDiag p 1) h = spinDiag p h := by
  rw [spinSym, Matrix.mul_assoc, spin_diag_action, ← Matrix.mul_assoc,
    spin_lift_unit, Matrix.one_mul]

theorem spin_image_diag (p : ℝ) (n : ℕ) :
    spinImage (spinDiag p 1) n = spinRecord p n := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b
  · subst b
    rw [spinImage, Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply, Matrix.smul_apply,
      spin_sym_diag, smul_eq_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      rw [spinRecord, Matrix.diagonal_apply_eq, spinDiag, spinDiag, Matrix.diagonal_apply_eq]
      exact (spin_diag_weight p n a.val (n-2*a.val) i.val (by omega)
        (Nat.le_of_lt_succ i.isLt)).symm
    · simp [spinRecord, spinDiag, hij]
  · rw [spinImage, Matrix.blockDiagonal'_apply_ne _ _ _ h]
    simp [spinRecord, h]

end QuantumCommon
