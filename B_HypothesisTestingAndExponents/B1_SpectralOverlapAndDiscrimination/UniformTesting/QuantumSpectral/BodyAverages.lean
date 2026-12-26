import QuantumSpectral.OneBody
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality

private theorem left_smul {k : ℕ} (t : ℝ) (X : Space m) (Y : Space k) :
    matTensor (t • X) Y = t • matTensor X Y := by
  ext
  simp only [matTensor_apply,Matrix.smul_apply,smul_mul_assoc]

private theorem right_smul {k : ℕ} (t : ℝ) (X : Space m) (Y : Space k) :
    matTensor X (t • Y) = t • matTensor X Y := by
  ext
  simp only [matTensor_apply,Matrix.smul_apply,mul_smul_comm]

theorem body_sum {I : Type} [Fintype I] (w : I → ℝ) (A : I → Space m) (n : ℕ) :
    ∑ i, w i • body (A i) n = body (∑ i, w i • A i) n := by
  induction n with
  | zero =>
    change (∑ i, w i • (0 : Space 1)) = 0
    simp
  | succ n ih =>
    change (∑ i, w i • (matTensor (body (A i) n) (1 : Space m) +
      matTensor (1 : Space (m^n)) (A i))) = matTensor (body (∑ i, w i • A i) n) (1 : Space m) +
      matTensor (1 : Space (m^n)) (∑ i, w i • A i)
    simp only [smul_add,Finset.sum_add_distrib,matTensor_sum_right,
      ← ih,matTensor_sum_left,left_smul,right_smul]

theorem body_mono {X Y : Space m} (h : X ≤ Y) (n : ℕ) :
    body X n ≤ body Y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change matTensor (body X n) (1 : Space m) + matTensor (1 : Space (m^n)) X ≤
      matTensor (body Y n) (1 : Space m) + matTensor (1 : Space (m^n)) Y
    rw [Matrix.le_iff,add_sub_add_comm]
    apply PosSemidef.add
    · convert tensor_pair_positive (Matrix.le_iff.mp ih) (PosSemidef.one (n := Fin m)) using 1
      ext i j
      simp [matTensor_apply,sub_mul]
    · convert tensor_pair_positive (PosSemidef.one (n := Fin (m^n))) (Matrix.le_iff.mp h) using 1
      ext i j
      simp [matTensor_apply,mul_sub]

theorem body_unit (m n : ℕ) : body (1 : Space m) n = (n:ℝ) • (1 : Space (m^n)) := by
  induction n with
  | zero =>
    change (0 : Space 1) = ((0:ℕ):ℝ) • (1 : Space 1)
    simp
  | succ n ih =>
    rw [body,ih,left_smul,matTensor_one,Nat.cast_succ,add_smul,one_smul]
    rfl

end QuantumSpectral