import QuantumCommon.SpinRecord
import QuantumCommon.SpinSeat
import QuantumCommon.EnergyBlock

/-! The projections and state blocks in a common rotated basis. -/
noncomputable section
namespace QuantumCommon
open Matrix

variable {m : ℕ} (W : Matrix (spinSpace m) (spinSpace m) ℂ) (hW : Wᴴ * W = 1)

def targetProj (b : Fin (m/2+1)) : Matrix (spinSpace m) (spinSpace m) ℂ :=
  (W * spinSeat m b) * (W * spinSeat m b)ᴴ

theorem target_hermitian (b : Fin (m/2+1)) : (targetProj W b)ᴴ = targetProj W b := by
  rw [targetProj, conjTranspose_mul, conjTranspose_conjTranspose]

theorem target_one (m : ℕ) (b : Fin (m/2+1)) :
    targetProj (m := m) 1 b = spinSeat m b * (spinSeat m b)ᴴ := by
  rw [targetProj, Matrix.one_mul]

theorem target_turn (m : ℕ) {c s : ℝ} (hu : c^2+s^2 = 1) (b : Fin (m/2+1)) :
    targetProj (spinTurn c s m) b = spinSeat m b * (spinSeat m b)ᴴ := by
  rw [targetProj, spinTurn, spin_seat_action, conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc (spinSeat m b), spin_unitary_rows hu, Matrix.mul_one]

include hW

theorem target_unit (b : Fin (m/2+1)) :
    (W * spinSeat m b)ᴴ * (W * spinSeat m b) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul,
    spin_seat_unit]

theorem target_orthogonal {a b : Fin (m/2+1)} (h : a ≠ b) :
    targetProj W a * targetProj W b = 0 := by
  have ha : (spinSeat m a)ᴴ * spinSeat m b = 0 := by
    rw [spinSeat, spinSeat, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      spin_sub_product, Matrix.one_mul]
    ext i j
    simp [Matrix.submatrix_apply, h]
  have hb : (W * spinSeat m a)ᴴ * (W * spinSeat m b) = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, ha]
  rw [targetProj, targetProj, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (W * spinSeat m b),
    hb, Matrix.mul_zero, Matrix.zero_mul]

theorem target_square (b : Fin (m/2+1)) :
    targetProj W b * targetProj W b = targetProj W b := by
  rw [targetProj, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (W * spinSeat m b),
    target_unit W hW, Matrix.mul_one]

theorem target_full : ∑ b, targetProj W b = 1 := by
  calc
    _ = W * (∑ b, spinSeat m b * (spinSeat m b)ᴴ) * Wᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      rw [targetProj, conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = 1 := by rw [spin_seat_full, Matrix.mul_one, mul_eq_one_comm.mp hW]

theorem target_complete : ∑ b, (targetProj W b)ᴴ * targetProj W b = 1 := by
  simp_rw [target_hermitian, target_square W hW, target_full W hW]

theorem target_diagonal (f : spinSpace m → ℂ) (b : Fin (m/2+1)) :
    (W * diagonal f * Wᴴ) * (W * spinSeat m b) =
      (W * spinSeat m b) * diagonal (fun i => f ⟨b,i⟩) := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ Wᴴ W, hW, Matrix.mul_one,
    Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  ext x i
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, spin_seat_apply]
  split
  · subst x
    rw [mul_one, one_mul]
  · rw [mul_zero, zero_mul]

theorem target_block (p : ℝ) (b : Fin (m/2+1)) :
    targetProj W b * (W * spinRecord p m * Wᴴ) * (targetProj W b)ᴴ =
      spinBlock p m b.val (W * spinSeat m b) := by
  rw [target_hermitian, spinRecord, targetProj,
    Matrix.mul_assoc _ (W * diagonal _ * Wᴴ), ← Matrix.mul_assoc (W * diagonal _ * Wᴴ),
    target_diagonal W hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (W * spinSeat m b), target_unit W hW, Matrix.mul_one]
  rfl

end QuantumCommon
