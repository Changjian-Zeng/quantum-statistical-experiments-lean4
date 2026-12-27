import SpcPolar

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker


variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

theorem bundle_effect (V : CPTPMap I D) (W : Matrix (Fin V.krausLen × D) I ℂ)
    {t : ℝ} (h : ‖W-KCol V.toCPMap‖ ≤ t) (ht : t ≤ 1) :
    ‖1-(bundle W).krausSum‖ ≤ 3*t := by
  let K := KCol V.toCPMap
  have hk : ‖K‖ ≤ 1 := column_limit (le_of_eq V.trace_preserving)
  have hw : ‖W‖ ≤ 2 := by
    change ‖W-K‖ ≤ t at h
    linarith [norm_sub_norm_le W K]
  have h1 : Kᴴ * K = 1 := (column_gram _).trans V.trace_preserving
  have e : 1-(bundle W).krausSum = -((W-K)ᴴ*W + Kᴴ*(W-K)) := by
    rw [bundle_gram,← h1,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [e,norm_neg]
  apply (norm_add_le _ _).trans
  have e1 := l2_opNorm_mul (W-K)ᴴ W
  have e2 := l2_opNorm_mul Kᴴ (W-K)
  rw [l2_opNorm_conjTranspose] at e1 e2
  change ‖W-K‖ ≤ t at h
  linarith [mul_le_mul h hw (norm_nonneg W) ((norm_nonneg _).trans h),
    mul_le_mul hk h (norm_nonneg _) zero_le_one]

theorem exp_margin (x : ℝ) {y : ℝ} (h : |x|+10 ≤ y) (m : ℕ) (hm : 1 ≤ m) :
    10 * Real.exp (-y*m) ≤ Real.exp (-x*m) := by
  have hc : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  apply (mul_le_mul_of_nonneg_right (show 10 ≤ Real.exp 10 by
    linarith [Real.add_one_le_exp 10]) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right ((add_le_add_left (le_abs_self x) 10).trans h)
    (Nat.cast_nonneg (α := ℝ) m)]

end SupportCompletion
