import AcoBase

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G]

scoped notation "FDiag" => (fun {I : Type} [DecidableEq I] (m : I → ℝ) =>
  Matrix.diagonal (fun i => (m i:ℂ)))

omit [Fintype I] in
theorem f_diag_conj (m : I → ℝ) : (FDiag m)ᴴ = FDiag m := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.conjTranspose_apply,h,Ne.symm]

theorem f_diag_cancel (m : I → ℝ) (hm : ∀ i, 0 < m i) :
    FDiag m * FDiag (fun i => (m i)⁻¹) = 1 ∧ FDiag (fun i => (m i)⁻¹) * FDiag m = 1 := by
  simp [Matrix.diagonal_mul_diagonal,(hm _).ne']

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem f_row_zero {B : Sq I} (hp : B.PosDef) {U : Matrix J I ℂ} {j : J}
    (h : (U * B * Uᴴ) j j = 0) : U j = 0 := by
  by_contra hn
  have hv : star (U j) ≠ 0 := by simpa using hn
  have he := hp.dotProduct_mulVec_pos hv
  rw [star_star,Matrix.dotProduct_mulVec] at he
  rw [Matrix.mul_apply'] at h
  exact he.ne' h

omit [DecidableEq I] in
theorem f_weight_nonneg {B : Sq I} (hp : B.PosSemidef) (U : Matrix J I ℂ)
    {m : J → ℝ} (hm : ∀ j, 0 < m j) :
    0 ≤ (FDiag m * (U * B * Uᴴ)).trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Matrix.diag_apply,Matrix.diagonal_mul]
  exact mul_nonneg (Complex.real_le_real.mpr (hm j).le)
    (hp.mul_mul_conjTranspose_same U).diag_nonneg

omit [DecidableEq I] in
theorem f_weight_zero {B : Sq I} (hp : B.PosDef) {U : Matrix J I ℂ}
    {m : J → ℝ} (hm : ∀ j, 0 < m j)
    (h : (FDiag m * (U * B * Uᴴ)).trace = 0) : U = 0 := by
  rw [Matrix.trace] at h
  simp only [Matrix.diag_apply,Matrix.diagonal_mul] at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (Complex.real_le_real.mpr (hm j).le)
      (hp.posSemidef.mul_mul_conjTranspose_same U).diag_nonneg)).mp h
  ext i j
  have he := (mul_eq_zero.mp (hz i (mem_univ i))).resolve_left
    (Complex.real_lt_real.mpr (hm i)).ne'
  exact congrFun (f_row_zero hp he) j

end ArithmeticCriticalObstruction
