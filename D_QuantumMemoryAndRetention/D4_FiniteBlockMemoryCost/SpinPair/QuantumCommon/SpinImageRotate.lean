import QuantumCommon.SpinImage

namespace QuantumCommon

open Matrix BlockDiagMemory

theorem spin_sym_unit (W : Matrix (Fin 2) (Fin 2) ℂ) (h : ℕ) (hu : Wᴴ * W = 1) :
    (spinSym W h)ᴴ * spinSym W h = 1 := by
  rw [spin_sym_star, ← spin_sym_mul, hu, spinSym, tensorPowerMat_one, Matrix.mul_one,
    spin_lift_unit]

theorem spin_action_unit (W : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (hu : Wᴴ * W = 1) :
    (spinAction W n)ᴴ * spinAction W n = 1 := by
  rw [spinAction, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
  simp_rw [fun h => spin_sym_unit W h hu]
  exact blockDiagonal'_one

theorem spin_sym_bits (c s : ℝ) (h : ℕ) :
    spinSym (spinBits c s) h = spinMatrix c s h :=
  spin_tensor c s h

theorem spin_action_bits (c s : ℝ) (n : ℕ) :
    spinAction (spinBits c s) n = spinTurn c s n := by
  simp only [spinAction, spinTurn, spin_sym_bits]

theorem spin_image_rotate (A W : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (hu : Wᴴ * W = 1) :
    spinImage (W * A * Wᴴ) n = spinAction W n * spinImage A n * (spinAction W n)ᴴ := by
  have hd : (W * A * Wᴴ).det = A.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm W.det, mul_assoc, ← Matrix.det_mul,
      mul_eq_one_comm.mp hu, Matrix.det_one, mul_one]
  rw [spinImage, spinAction, spinImage, blockDiagonal'_conjTranspose,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  simp only [hd, spin_sym_mul, spin_sym_star, Matrix.mul_smul, Matrix.smul_mul]

end QuantumCommon
