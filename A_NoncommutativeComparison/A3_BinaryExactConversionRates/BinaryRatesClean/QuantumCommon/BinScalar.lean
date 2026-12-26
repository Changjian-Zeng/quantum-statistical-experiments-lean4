import QuantumCommon.BinCompression

/-! One-column compression of a diagonal matrix and its shifted inverse. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Finset BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type}

def binScalarColumn (u : I → ℂ) : Matrix I Unit ℂ := Matrix.of fun i _ => u i

theorem binScalar_proj (u : I → ℂ) :
    binScalarColumn u * (binScalarColumn u)ᴴ = vecProj u := by
  ext i j : 1
  simp [Matrix.mul_apply, binScalarColumn, vecProj, vecMulVec]

variable [Fintype I]

theorem binScalar_gram {u : I → ℂ} (hu : star u ⬝ᵥ u = 1) :
    (binScalarColumn u)ᴴ * binScalarColumn u = 1 := by
  ext i j : 1
  cases i
  cases j
  simpa only [Matrix.mul_apply, binScalarColumn, conjTranspose_apply, of_apply,
    Matrix.one_apply_eq, dotProduct, Pi.star_apply] using hu

theorem binScalar_eval (u : I → ℂ) (x : I → ℝ) :
    (binEval (binEffects (binScalarColumn u)) x) () () =
      ((∑ i, x i * (star (u i) * u i).re : ℝ) : ℂ) := by
  simp only [binEval, Matrix.sum_apply, Matrix.smul_apply, binEffects, binScalarColumn,
    vecMulVec_apply, Pi.star_apply, of_apply, Complex.real_smul,
    Complex.ofReal_sum, Complex.ofReal_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (star (u i)) (u i), Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

variable [DecidableEq I]

theorem binScalar_inverse {x : I → ℝ} {t : ℝ} (hx : ∀ i, 0 < x i) (ht : 0 < t) :
    (realDiag x + t • (1 : Sq I))⁻¹ = realDiag (fun i => (x i+t)⁻¹) := by
  have h : realDiag x + t • (1 : Sq I) = realDiag (fun i => x i+t) := by
    unfold realDiag
    ext i j
    by_cases e : i = j
    · subst j; simp [Complex.real_smul]
    · simp [one_apply_ne e, e]
  rw [h]
  apply inv_eq_right_inv
  unfold realDiag
  rw [diagonal_mul_diagonal]
  convert diagonal_one (n := I) (α := ℂ) using 2
  funext i
  have hn : x i+t ≠ 0 := (add_pos (hx i) ht).ne'
  simp only [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn)]

theorem binScalar_resolvent {x : I → ℝ} {t : ℝ} (H : Matrix I G ℂ)
    (hx : ∀ i, 0 < x i) (ht : 0 < t) :
    Hᴴ * (realDiag x + t • (1 : Sq I))⁻¹ * H =
      binEval (binEffects H) (fun i => (x i+t)⁻¹) := by
  rw [binScalar_inverse hx ht, binEffects_eval]

end QuantumCommon
