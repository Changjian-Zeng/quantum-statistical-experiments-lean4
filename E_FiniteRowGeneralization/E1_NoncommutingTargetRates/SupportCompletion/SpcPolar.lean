import SpcUnpack

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] {r : ℕ}

theorem unstack (K : Matrix (Fin r × D) I ℂ) (X : Sq I) :
    (bundle (1 : Sq (Fin r × D))).apply (K * X * Kᴴ) = (bundle K).apply X := by
  apply Finset.sum_congr rfl
  intro i _
  have e : (bundle (1 : Sq (Fin r × D))).kraus i * K = (bundle K).kraus i := by
    ext a b
    exact congrArg (fun M => M (i,a) b) (Matrix.one_mul K)
  rw [← e,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype D] [DecidableEq D] [DecidableEq I] in
theorem polar_rect (W V : Matrix D I ℂ) (X : Sq I) (t : ℝ) :
    let A := (t:ℂ) • (W+V)
    let B := W-V
    (A+B)*X*(A+B)ᴴ - (A-B)*X*(A-B)ᴴ =
      ((4*t:ℝ):ℂ) • (W*X*Wᴴ - V*X*Vᴴ) := by
  dsimp only
  simp only [conjTranspose_add,conjTranspose_sub,conjTranspose_smul,
    RCLike.star_def,Complex.conj_ofReal,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_sub,Complex.ofReal_ofNat,Complex.ofReal_mul]
  module

theorem bundle_distance (W V : Matrix (Fin r × D) I ℂ) (X : Sq I) (hx : IsQuantumState X)
    {t : ℝ} (h : ‖W-V‖ ≤ t) (hv : ‖V‖ ≤ 1) (ht : 0 < t) (ht' : t ≤ 1) :
    SplitCost ((bundle W).apply X - (bundle V).apply X) (8*t) := by
  let A := (t:ℂ) • (W+V)
  let B := W-V
  have hw : ‖W‖ ≤ 2 := by linarith [norm_sub_norm_le W V]
  have ha : ‖A‖ ≤ t*3 := by
    unfold A
    rw [norm_smul,Complex.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) ht.le
  have tr (K : Matrix (Fin r × D) I ℂ) (hk : ‖K‖ ≤ 4*t) :
      ((bundle K).apply X).trace.re ≤ (4*t)^2 := by
    rw [CPMap.apply_trace,bundle_gram]
    exact (trim_sandwich_trace K X hx).trans (pow_le_pow_left₀ (norm_nonneg _) hk 2)
  apply split_scale_back (r := 4*t) (by positivity)
  refine ⟨_,_,(bundle (A+B)).apply_posSemidef hx.1,(bundle (A-B)).apply_posSemidef hx.1,?_,?_⟩
  · rw [← unstack W,← unstack V,← unstack (A+B),← unstack (A-B),← CPMap.apply_sub,← CPMap.apply_sub,
      ← CPMap.apply_smul]
    exact congrArg _ (polar_rect W V X t).symm
  have hb : ‖B‖ ≤ t := h
  linarith [tr (A+B) ((norm_add_le _ _).trans (by linarith)),
    tr (A-B) ((norm_sub_le _ _).trans (by linarith))]

end SupportCompletion
