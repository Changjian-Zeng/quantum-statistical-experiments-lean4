import QuantumCommon.SpinPlace

noncomputable section
namespace QuantumCommon

open Matrix

def spinSeat (n : ℕ) (b : Fin (n/2+1)) :
    Matrix (spinSpace n) (Fin (n-2*b.val+1)) ℂ :=
  (1 : Matrix (spinSpace n) (spinSpace n) ℂ).submatrix id (fun i => ⟨b,i⟩)

theorem spin_seat_apply (n : ℕ) (b : Fin (n/2+1)) (x : spinSpace n)
    (i : Fin (n-2*b.val+1)) :
    spinSeat n b x i = if x = ⟨b,i⟩ then 1 else 0 := by
  rw [spinSeat, Matrix.submatrix_apply, Matrix.one_apply, id_eq]

theorem spin_seat_unit (n : ℕ) (b : Fin (n/2+1)) :
    (spinSeat n b)ᴴ * spinSeat n b = 1 := by
  rw [spinSeat, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    spin_sub_product, Matrix.one_mul]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply]

theorem spin_seat_full (n : ℕ) :
    ∑ b, spinSeat n b * (spinSeat n b)ᴴ = 1 := by
  let I : Matrix (spinSpace n) (spinSpace n) ℂ := 1
  apply Eq.trans _ (show I * Iᴴ = 1 by simp [I])
  ext x y
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun b _ => by rw [Matrix.mul_apply]; rfl

theorem spin_seat_action (n : ℕ)
    (D : ∀ b : Fin (n/2+1), Matrix (Fin (n-2*b.val+1)) (Fin (n-2*b.val+1)) ℂ)
    (b : Fin (n/2+1)) :
    blockDiagonal' D * spinSeat n b = spinSeat n b * D b := by
  ext ⟨a,i⟩ j
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ⟨b,j⟩ (Finset.mem_univ _)]
  · rw [spin_seat_apply, ite_eq_left rfl, mul_one, Matrix.mul_apply]
    by_cases h : a = b
    · subst b
      rw [Matrix.blockDiagonal'_apply_eq]
      simp [spin_seat_apply]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      simp [spin_seat_apply, h]
  · intro y _ hy
    rw [spin_seat_apply, ite_eq_right hy, mul_zero]

theorem spin_seat_blocks (n : ℕ)
    (D : ∀ b : Fin (n/2+1), Matrix (Fin (n-2*b.val+1)) (Fin (n-2*b.val+1)) ℂ) :
    ∑ b, spinSeat n b * D b * (spinSeat n b)ᴴ = blockDiagonal' D := by
  simp_rw [← spin_seat_action n D, Matrix.mul_assoc]
  rw [← Matrix.mul_sum, spin_seat_full, Matrix.mul_one]

theorem spin_seat_trace {m : ℕ} (F : Matrix (spinSpace m) (spinSpace m) ℂ) :
    ∑ t, ((spinSeat m t)ᴴ * F * spinSeat m t).trace.re = F.trace.re := by
  rw [← Complex.re_sum]
  simp_rw [Matrix.trace_mul_comm ((spinSeat m _)ᴴ * F) (spinSeat m _),
    ← Matrix.mul_assoc]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, spin_seat_full, Matrix.one_mul]

end QuantumCommon
