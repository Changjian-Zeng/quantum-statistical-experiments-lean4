import QuantumCommon.AtForwardPartial
import QuantumCommon.AtReturnTensor

/-! Expand a power without identifying repeated words. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2200000

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
  {n : ℕ} {U : Sq (Fin n → I)} {V : D → Sq I} {r w : D → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem atForward_expand (V : D → Sq I) (w : D → ℝ) (n : ℕ) :
    tensorPowerMat (∑ j, (w j:ℂ) • V j) n =
      ∑ f : Fin n → D, (((∏ i, w (f i):ℝ):ℂ) • jdInitialWord (fun i => V (f i))) := by
  simp only [atReturn_scale]
  ext x y : 1
  simp only [tensorPowerMat_apply, Matrix.sum_apply, jdInitialWord, Matrix.of_apply]
  exact Fintype.prod_sum (fun i j => ((w j:ℂ) • V j) (x i) (y i))

omit [DecidableEq I] [Fintype D] in
theorem atForward_word_partial (hv : ∀ j, V j * (V j)ᴴ * V j = V j)
    (f : Fin n → D) :
    let W := jdInitialWord (fun i => V (f i))
    W*Wᴴ*W = W := by
  simp only [jdInitial_word_star, jdInitial_word_mul, hv]

omit [DecidableEq I] [Fintype D] in
theorem atForward_word_mass (hr : ∀ j, ((V j)ᴴ * V j).trace = (r j:ℂ))
    (f : Fin n → D) :
    let W := jdInitialWord (fun i => V (f i))
    (Wᴴ*W).trace.re = ∏ i, r (f i) := by
  simp only [jdInitial_word_star, jdInitial_word_mul, atReturn_trace, hr,
    ← Complex.ofReal_prod, Complex.ofReal_re]

theorem atForward_sum (hu : U*Uᴴ*U = U) (hv : ∀ j, V j * (V j)ᴴ * V j = V j)
    (hr : ∀ j, ((V j)ᴴ * V j).trace = (r j:ℂ)) (hw : ∀ j, 0 < w j) :
    ‖(Uᴴ * tensorPowerMat (∑ j, (w j:ℂ) • V j) n).trace‖ ≤
      ∑ f : Fin n → D, (∏ i, w (f i)) * min (Uᴴ*U).trace.re (∏ i, r (f i)) := by
  rw [atForward_expand, Matrix.mul_sum, trace_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun f _ => ?_
  have hp : 0 ≤ ∏ i, w (f i) := Finset.prod_nonneg fun _ _ => (hw _).le
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hp, ← atForward_word_mass hr f]
  exact mul_le_mul_of_nonneg_left (atForward_partial hu (atForward_word_partial hv f)) hp

end QuantumCommon
