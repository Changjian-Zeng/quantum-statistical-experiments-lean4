import QuantumCommon.SpinSeat

noncomputable section
namespace QuantumCommon

open Matrix BlockDiagMemory

variable {n m : ℕ} (K : CPTPMap (spinSpace n) (spinSpace m))

def spinSlice (b : Fin (n/2+1)) (t : Fin (m/2+1)) (j : Fin K.krausLen) :
    Matrix (Fin (m-2*t.val+1)) (Fin (n-2*b.val+1)) ℂ :=
  (spinSeat m t)ᴴ * K.kraus j * spinSeat n b

theorem spin_slice_rank {k : ℕ} (hk : ∀ j, (K.kraus j).rank ≤ k)
    (b : Fin (n/2+1)) (t : Fin (m/2+1)) (j : Fin K.krausLen) :
    (spinSlice K b t j).rank ≤ k :=
  (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (hk j))

theorem spin_slice_full (b : Fin (n/2+1)) :
    ∑ t, ∑ j, (spinSlice K b t j)ᴴ * spinSlice K b t j = 1 := by
  rw [Finset.sum_comm]
  calc
    _ = (spinSeat n b)ᴴ * (∑ j, (K.kraus j)ᴴ * K.kraus j) * spinSeat n b := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = (spinSeat n b)ᴴ * (K.kraus j)ᴴ *
            (∑ t, spinSeat m t * (spinSeat m t)ᴴ) * K.kraus j * spinSeat n b := by
          rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
          apply Finset.sum_congr rfl
          intro t _
          simp only [spinSlice, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        _ = _ := by rw [spin_seat_full, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [K.trace_preserving, Matrix.mul_one, spin_seat_unit]

theorem spin_slice_apply
    (D : ∀ b : Fin (n/2+1), Matrix (Fin (n-2*b.val+1)) (Fin (n-2*b.val+1)) ℂ)
    (t : Fin (m/2+1)) :
    (spinSeat m t)ᴴ * K.apply (blockDiagonal' D) * spinSeat m t =
      ∑ b, ∑ j, spinSlice K b t j * D b * (spinSlice K b t j)ᴴ := by
  change (spinSeat m t)ᴴ * (∑ j, K.kraus j * blockDiagonal' D * (K.kraus j)ᴴ) *
    spinSeat m t = _
  rw [← spin_seat_blocks n D, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_comm
    (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp only [spinSlice, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

end QuantumCommon
