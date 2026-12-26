import QuantumCommon.ReadoutBinary
import QuantumCommon.ReadoutTest
import QuantumCommon.SignedTest

/-! Testing a weighted family of rank-one operators. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F I J : Type} [Fintype F] [Fintype J]

theorem test_row_eq (M : I → Matrix F F ℂ) (x : J → F → ℂ) (p : J → ℝ) (l : I) :
    testRow M (∑ i, (p i : ℂ) • vecProj (x i)) l = ∑ i, p i * readoutLaw M (x i) l := by
  have hv (v : F → ℂ) : (M l * vecProj v).trace = star v ⬝ᵥ (M l *ᵥ v) := by
    rw [vecProj, Matrix.mul_vecMulVec]
    simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct, mul_comm]
  simp only [testRow, readoutLaw, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hv]

variable {M : I → Matrix F F ℂ}

theorem test_row_nonneg (hm : ∀ l, (M l).PosSemidef)
    (x : J → F → ℂ) {p : J → ℝ} (hp : ∀ i, 0 ≤ p i) (l : I) :
    0 ≤ testRow M (∑ i, (p i : ℂ) • vecProj (x i)) l := by
  rw [test_row_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) ((hm l).re_dotProduct_nonneg _)

/-- The same operator inequality controls each readout separately. -/
theorem frame_test [DecidableEq F] (hm : ∀ l, (M l).PosSemidef) (v : J → F → ℂ)
    (p : J → ℝ) {P : Matrix F F ℂ}
    (h : ∑ i, (p i : ℂ) • vecProj (v i) ≤ (2 : ℂ) • P) (l : I) :
    ∑ i, p i * readoutLaw M (v i) l ≤ 2 * testRow M P l := by
  have hs := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have hr := (Complex.le_def.mp (positive_trace_product (hm l) hs).1).1
  rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.zero_re] at hr
  rw [← test_row_eq]
  unfold testRow
  simpa only [two_mul, Complex.add_re] using sub_nonneg.mp hr

end QuantumCommon
