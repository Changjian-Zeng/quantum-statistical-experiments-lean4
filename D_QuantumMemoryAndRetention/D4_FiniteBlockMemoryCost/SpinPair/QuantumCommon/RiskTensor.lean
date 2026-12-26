import QuantumCommon.Amplify
import QuantumCommon.SignedTest

/-! Tensor powers preserve positive order and multiply testing probabilities. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {F : Type} [Fintype F] [DecidableEq F] {A B P : Matrix F F ℂ}

theorem risk_tensor_mono (ha : A.PosSemidef) (h : A ≤ B) (n : ℕ) :
    tensorPowerMat A n ≤ tensorPowerMat B n := by
  have hb := Matrix.nonneg_iff_posSemidef.mp (ha.nonneg.trans h)
  have hd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  induction n with
  | zero =>
    exact le_of_eq (by ext; simp [tensorPowerMat_apply])
  | succ n ih =>
    have he : B ⊗ₖ tensorPowerMat B n - A ⊗ₖ tensorPowerMat A n =
        B ⊗ₖ (tensorPowerMat B n - tensorPowerMat A n) +
        (B - A) ⊗ₖ tensorPowerMat A n := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]
      ring
    have hp := (hb.kronecker (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr ih))).add
      (hd.kronecker (tensorPowerMat_posSemidef ha n))
    rw [← he] at hp
    rw [step_tensor, step_tensor, ← sub_nonneg]
    exact (hp.submatrix (stepWord F n)).nonneg

theorem risk_tensor_expect (ha : A.PosSemidef) (hp : P.PosSemidef) (n : ℕ) :
    (tensorPowerMat A n * tensorPowerMat P n).trace.re = (A * P).trace.re ^ n := by
  have he : ((A * P).trace.re : ℂ) = (A * P).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp (positive_trace_product ha hp).1).2
  rw [tensorPowerMat_mul, tensorPowerMat_trace, ← he, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]

end QuantumCommon

