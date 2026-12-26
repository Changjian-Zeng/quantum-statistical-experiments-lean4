import QuantumCommon.Core

/-! A bound for the absolute measurement responses of a complex matrix. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {F I J : Type} [Fintype F] [DecidableEq F] [Fintype I] [Fintype J]

omit [DecidableEq F] in
private theorem gap_read_outer (x y : F → ℂ) :
    ‖(vecMulVec x (star y)).trace‖ ≤
      ((∑ t, ‖x t‖ ^ 2) + ∑ t, ‖y t‖ ^ 2) / 2 := by
  rw [Matrix.trace, ← Finset.sum_add_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro t _
  rw [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, norm_mul, norm_star]
  nlinarith [sq_nonneg (‖x t‖ - ‖y t‖)]

omit [DecidableEq F] in
private theorem gap_read_sandwich (A : Matrix F F ℂ) (x y : F → ℂ) :
    (Aᴴ * A * vecMulVec x (star y)).trace = (vecMulVec (A *ᵥ x) (star (A *ᵥ y))).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

private theorem gap_read_positive {D : Matrix F F ℂ} (hd : D.PosSemidef) (x y : F → ℂ) :
    ‖(D * vecMulVec x (star y)).trace‖ ≤
      ((D * vecProj x).trace.re + (D * vecProj y).trace.re) / 2 := by
  obtain ⟨A, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd.nonneg
  rw [Matrix.star_eq_conjTranspose] at ha
  have he (u : F → ℂ) : (D * vecProj u).trace.re = ∑ t, ‖(A *ᵥ u) t‖ ^ 2 := by
    rw [ha, vecProj, gap_read_sandwich, ← vecProj, vecProj_trace, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  rw [he, he, ha, gap_read_sandwich]
  exact gap_read_outer _ _

/-- A single pair of vectors need not be normalized or mutually orthogonal. -/
theorem gap_read_one (D : J → Matrix F F ℂ) (hd : ∀ j, (D j).PosSemidef)
    (hs : ∑ j, D j = 1) (x y : F → ℂ) :
    ∑ j, ‖(D j * vecMulVec x (star y)).trace‖ ≤
      ((∑ t, ‖x t‖ ^ 2) + ∑ t, ‖y t‖ ^ 2) / 2 := by
  have he (u : F → ℂ) : (∑ j, (D j * vecProj u).trace.re) = ∑ t, ‖u t‖ ^ 2 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hs, Matrix.one_mul,
      vecProj_trace, ← Complex.ofReal_sum, Complex.ofReal_re]
  refine (Finset.sum_le_sum (fun j _ => gap_read_positive (hd j) x y)).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, he, he]

/-- A rank-one expansion with nonnegative coefficients controls the total
absolute response of any measurement, without requiring the matrix to be
Hermitian. -/
theorem gap_read (D : J → Matrix F F ℂ) (hd : ∀ j, (D j).PosSemidef)
    (hs : ∑ j, D j = 1) {X : Matrix F F ℂ}
    (x y : I → F → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : X = ∑ i, (w i : ℂ) • vecMulVec (x i) (star (y i))) :
    ∑ j, ‖(D j * X).trace‖ ≤
      ((∑ i, w i * ∑ t, ‖x i t‖ ^ 2) + ∑ i, w i * ∑ t, ‖y i t‖ ^ 2) / 2 := by
  calc
    _ ≤ ∑ j, ∑ i, w i * ‖(D j * vecMulVec (x i) (star (y i))).trace‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [hx, Matrix.mul_sum, Matrix.trace_sum]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl ?_)
      intro i _
      rw [Matrix.mul_smul, Matrix.trace_smul, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hw i)]
    _ ≤ _ := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum, ← mul_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (gap_read_one D hd hs (x i) (y i)) (hw i)

end QuantumCommon
