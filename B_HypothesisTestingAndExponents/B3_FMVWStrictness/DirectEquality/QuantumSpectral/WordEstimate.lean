import QuantumSpectral.PathSpace
import Mathlib.Tactic.Linarith

/-! Bounding homogeneous matrix evaluations on the left and right images
of the Hilbert-Schmidt unit ball. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m : ℕ}

theorem word_mul (A B : Space m) (n : ℕ) :
    matTensorPow (A * B) n = matTensorPow A n * matTensorPow B n := by
  induction n with
  | zero => exact (Matrix.one_mul (1 : Space 1)).symm
  | succ n ih =>
    change matTensor (matTensorPow (A * B) n) (A * B) =
      matTensor (matTensorPow A n) A * matTensor (matTensorPow B n) B
    rw [matTensor_mul, ih]

theorem word_adj (A : Space m) (n : ℕ) :
    (matTensorPow A n)ᴴ = matTensorPow Aᴴ n := by
  induction n with
  | zero => exact Matrix.conjTranspose_one
  | succ n ih =>
    change (matTensor (matTensorPow A n) A)ᴴ = matTensor (matTensorPow Aᴴ n) Aᴴ
    rw [matTensor_conjTranspose, ih]

theorem word_sq (A : Space m) (n : ℕ) : sq (matTensorPow A n) = (sq A)^n := by
  have real : (Aᴴ * A).trace = (sq A : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).2.symm
  rw [sq, word_adj, ← word_mul, matTensorPow_trace, real, ← Complex.ofReal_pow,
    Complex.ofReal_re]

private theorem word_ball (A U : Space m) (hu : sq U ≤ 1) :
    ‖(Aᴴ * U).trace‖^2 ≤ sq A := by
  let c := (Aᴴ * U).trace
  let V := star c • U
  have one : (Aᴴ * V).trace = ((‖c‖^2 : ℝ) : ℂ) := by
    unfold V
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_pow]
    exact Complex.conj_mul' c
  have two : (Vᴴ * A).trace = ((‖c‖^2 : ℝ) : ℂ) := by
    have h := congrArg star one
    simpa only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      RCLike.star_def, Complex.conj_ofReal] using h
  have three : (Vᴴ * V).trace.re = ‖c‖^2 * sq U := by
    unfold V
    rw [conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.trace_smul, smul_eq_mul, RCLike.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rfl
  have diff := (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self (A - V)).trace_nonneg).1
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, one, two,
    Complex.sub_re, Complex.ofReal_re, three] at diff
  change ‖c‖^2 ≤ (Aᴴ * A).trace.re
  linarith only [diff, mul_le_mul_of_nonneg_left hu (sq_nonneg ‖c‖)]

private theorem power_ball (U : Space m) (hu : sq U ≤ 1) (n : ℕ) :
    sq (matTensorPow U n) ≤ 1 := by
  rw [word_sq]
  exact pow_le_one₀
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self U).trace_nonneg).1 hu

theorem eval_left {m n : ℕ} (X : Space (m^n)) (P Z : Space m) (hz : Z ∈ ballLeft P) :
    ‖evalWord n X Z‖^2 ≤ (Xᴴ * matTensorPow (P * Pᴴ) n * X).trace.re := by
  obtain ⟨U, hu, rfl⟩ := hz
  have bound := word_ball ((matTensorPow P n)ᴴ * X) _ (power_ball U hu n)
  simpa only [evalWord, sq, word_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← word_adj, Matrix.mul_assoc] using bound

set_option maxHeartbeats 500000 in
theorem eval_right {m n : ℕ} (Y : Space (m^n)) (Q Z : Space m) (hz : Z ∈ ballRight Q) :
    ‖evalWord n Y Z‖^2 ≤ (Y * matTensorPow (Qᴴ * Q) n * Yᴴ).trace.re := by
  obtain ⟨U, hu, rfl⟩ := hz
  have bound := word_ball (Y * (matTensorPow Q n)ᴴ) _ (power_ball U hu n)
  rw [sq, Matrix.trace_mul_comm _ (Y * (matTensorPow Q n)ᴴ)] at bound
  rw [evalWord, word_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simpa only [word_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← word_adj, Matrix.mul_assoc] using bound

end QuantumSpectral
