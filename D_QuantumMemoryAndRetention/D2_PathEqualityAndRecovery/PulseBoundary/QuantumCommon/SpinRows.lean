import QuantumCommon.SpinExact
import QuantumCommon.SpinSlice
import QuantumCommon.EnergyBlock

noncomputable section
namespace QuantumCommon

open Matrix BlockDiagMemory

def spinFirst (p : ℝ) (n : ℕ) (b : Fin (n/2+1)) :
    Matrix (Fin (n-2*b.val+1)) (Fin (n-2*b.val+1)) ℂ :=
  spinBlock p n b.val 1

def spinRow (p c s : ℝ) (n : ℕ) (b : Fin (n/2+1)) :
    Matrix (Fin (n-2*b.val+1)) (Fin (n-2*b.val+1)) ℂ :=
  spinBlock p n b.val (spinMatrix c s (n-2*b.val))

theorem spin_first_blocks (p : ℝ) (n : ℕ) :
    spinRecord p n = blockDiagonal' (spinFirst p n) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b
  · subst b
    rw [Matrix.blockDiagonal'_apply_eq, spinFirst, spinBlock, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one]
    by_cases hij : i = j
    · subst j
      simp [spinRecord]
    · simp [spinRecord, hij]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    simp [spinRecord, h]

theorem spin_second_blocks (p c s : ℝ) (n : ℕ) :
    spinSecond p c s n = blockDiagonal' (spinRow p c s n) := by
  rw [spinSecond, spinTurn, spin_first_blocks, Matrix.blockDiagonal'_conjTranspose,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  simp only [spinFirst, spinBlock, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]; rfl

theorem spin_first_seat (p : ℝ) (n : ℕ) (b : Fin (n/2+1)) :
    (spinSeat n b)ᴴ * spinRecord p n * spinSeat n b = spinFirst p n b := by
  rw [spin_first_blocks, Matrix.mul_assoc, spin_seat_action, ← Matrix.mul_assoc,
    spin_seat_unit, Matrix.one_mul]

theorem spin_second_seat (p c s : ℝ) (n : ℕ) (b : Fin (n/2+1)) :
    (spinSeat n b)ᴴ * spinSecond p c s n * spinSeat n b = spinRow p c s n b := by
  rw [spin_second_blocks, Matrix.mul_assoc, spin_seat_action, ← Matrix.mul_assoc,
    spin_seat_unit, Matrix.one_mul]

theorem spin_first_trace (p : ℝ) (n : ℕ) (b : Fin (n/2+1)) :
    (spinFirst p n b).trace.re = ∑ i : Fin (n-2*b.val+1), spinWeight p n b.val i := by
  rw [spinFirst, spin_block_trace _ _ _ _ (by simp), Complex.ofReal_re]

theorem spin_second_trace (p c s : ℝ) (n : ℕ) (b : Fin (n/2+1)) (hu : c^2+s^2=1) :
    (spinRow p c s n b).trace.re = ∑ i : Fin (n-2*b.val+1), spinWeight p n b.val i := by
  rw [spinRow, spin_block_trace _ _ _ _ (spin_unitary hu _), Complex.ofReal_re]

theorem spin_slice_trace {n m : ℕ} (K : CPTPMap (spinSpace n) (spinSpace m))
    (b : Fin (n/2+1)) (X : Matrix (Fin (n-2*b.val+1)) (Fin (n-2*b.val+1)) ℂ) :
    ∑ t, ∑ j, (spinSlice K b t j * X * (spinSlice K b t j)ᴴ).trace.re = X.trace.re := by
  calc
    _ = ((∑ t, ∑ j, (spinSlice K b t j)ᴴ * spinSlice K b t j) * X).trace.re := by
      simp only [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = _ := by rw [spin_slice_full, Matrix.one_mul]

end QuantumCommon
