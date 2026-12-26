import CircleRigidity

/-! The product with a two-dimensional auxiliary pair. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Finset
open scoped Kronecker

variable {I : Type} {x : I → ℝ} {u : I → ℂ} {d : Fin 2 → ℝ} {e : Fin 2 → ℂ}

def binTwoLift (x : I → ℝ) (d : Fin 2 → ℝ) (p : I × Fin 2) := x p.1 * d p.2

def binTwoVec (u : I → ℂ) (e : Fin 2 → ℂ) (p : I × Fin 2) := u p.1 * e p.2

theorem binTwoDiag [DecidableEq I] (x : I → ℝ) (d : Fin 2 → ℝ) :
    realDiag (binTwoLift x d) = realDiag x ⊗ₖ realDiag d := by
  simp only [realDiag, diagonal_kronecker_diagonal, binTwoLift, Complex.ofReal_mul]

theorem binTwoProj (u : I → ℂ) (e : Fin 2 → ℂ) :
    vecProj (binTwoVec u e) = vecProj u ⊗ₖ vecProj e := by
  ext i j : 1
  simp only [vecProj_apply, kroneckerMap_apply, binTwoVec, star_mul]
  ring

theorem binTwoPos (hx : ∀ i, 0 < x i) (hd : ∀ j, 0 < d j) (p : I × Fin 2) :
    0 < binTwoLift x d p :=
  mul_pos (hx _) (hd _)

def binTwoD : Fin 2 → ℝ := ![4/5,1/5]

def binTwoE : Fin 2 → ℂ := fun _ => (Real.sqrt (1/2) : ℂ)

theorem binTwoD_pos (j : Fin 2) : 0 < binTwoD j := by
  fin_cases j <;> norm_num [binTwoD]

theorem binTwoD_sum : ∑ j, binTwoD j = 1 := by
  norm_num [binTwoD, Fin.sum_univ_two]

theorem binTwoE_weight (j : Fin 2) : star (binTwoE j) * binTwoE j = ((1/2:ℝ) : ℂ) := by
  unfold binTwoE
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]

theorem binTwoE_unit : star binTwoE ⬝ᵥ binTwoE = 1 := by
  simp only [dotProduct, Pi.star_apply, binTwoE_weight, Fin.sum_univ_two]
  norm_num

theorem binTwoWeight (u : I → ℂ) (e : Fin 2 → ℂ) (p : I × Fin 2) :
    star (binTwoVec u e p) * binTwoVec u e p =
      (star (u p.1) * u p.1) * (star (e p.2) * e p.2) := by
  simp only [binTwoVec, star_mul]
  ring

variable [Fintype I]

theorem binTwoSum (hx : ∑ i, x i = 1) (hd : ∑ j, d j = 1) :
    ∑ p, binTwoLift x d p = 1 := by
  simp only [Fintype.sum_prod_type, binTwoLift, ← Finset.mul_sum, hd, mul_one, hx]

theorem binTwoUnit (hu : star u ⬝ᵥ u = 1) (he : star e ⬝ᵥ e = 1) :
    star (binTwoVec u e) ⬝ᵥ binTwoVec u e = 1 := by
  simp only [dotProduct, Pi.star_apply] at hu he ⊢
  simp only [Fintype.sum_prod_type, binTwoWeight, ← Finset.mul_sum, he, mul_one, hu]

theorem binTwoExpand (x : I → ℝ) (u : I → ℂ) (t : ℝ) :
    (∑ p, (binTwoLift x binTwoD p + t)⁻¹ *
      (star (binTwoVec u binTwoE p) * binTwoVec u binTwoE p).re) =
    ∑ i, ((x i * (4/5) + t)⁻¹ + (x i * (1/5) + t)⁻¹) * (star (u i) * u i).re / 2 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.sum_univ_two, binTwoWeight, binTwoE_weight, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, binTwoLift, binTwoD,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end QuantumCommon
