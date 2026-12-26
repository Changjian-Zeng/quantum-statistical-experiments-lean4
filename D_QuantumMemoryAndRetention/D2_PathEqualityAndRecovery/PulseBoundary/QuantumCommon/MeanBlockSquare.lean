import QuantumCommon.MeanBasic
import Diag

/-! If a Hermitian matrix squares below the square of a positive
matrix, then the Hermitian matrix is bounded by that matrix. We check
the inequality on eigenvectors of the difference, without assuming
that the two original matrices commute. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {I : Type} [Fintype I] [DecidableEq I] {D Y C U : Sq I}

theorem mean_block_congr_mul (hu : U * Uᴴ = 1) (A B : Sq I) :
    Uᴴ * (A*B) * U = (Uᴴ*A*U) * (Uᴴ*B*U) := by
  simp only [← Matrix.mul_assoc,Matrix.mul_assoc _ U Uᴴ,hu,Matrix.mul_one]

theorem mean_block_diag_sign {f : I → ℝ} (hd : D.PosSemidef)
    (hp : (D * realDiag f + realDiag f * D - realDiag f * realDiag f).PosSemidef) :
    ∀ i, 0 ≤ f i := by
  intro i
  have hd' := (Complex.nonneg_iff.mp (hd.diag_nonneg (i:=i))).1
  have h := (Complex.nonneg_iff.mp (hp.diag_nonneg (i:=i))).1
  simp only [realDiag, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.diagonal_apply_eq, Complex.sub_re, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at h
  by_contra! hf
  nlinarith only [h,mul_nonpos_of_nonneg_of_nonpos hd' hf.le, sq_pos_of_ne_zero hf.ne]

theorem mean_block_square (hd : D.PosSemidef) (hy : Y.IsHermitian)
    (h : (D * D - Y * Y).PosSemidef) : (D - Y).PosSemidef := by
  let C := D - Y
  have hc : C.IsHermitian := hd.1.sub hy
  let U : Sq I := hc.eigenvectorUnitary
  let f := hc.eigenvalues
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hc.eigenvectorUnitary
  have hw : U * Uᴴ = 1 := Unitary.coe_mul_star_self hc.eigenvectorUnitary
  have ec : C = U * realDiag f * Uᴴ := spec_eq hc
  have eu : Uᴴ * C * U = realDiag f := by
    rw [ec,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  have e : D*D - Y*Y = D*C + C*D - C*C := by
    unfold C
    simp only [Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [e] at h
  have hp := h.conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
    mean_block_congr_mul hw,mean_block_congr_mul hw,mean_block_congr_mul hw,eu] at hp
  have hf := mean_block_diag_sign (hd.conjTranspose_mul_mul_same U) hp
  change C.PosSemidef
  rw [ec]
  apply PosSemidef.mul_mul_conjTranspose_same
  exact PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨hf i,rfl⟩

end QuantumCommon
