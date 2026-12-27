import CtTrimCost

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
theorem trim_square_sum (A B X : Sq I) :
    (A + B) * X * (A + B)ᴴ + (A - B) * X * (A - B)ᴴ =
      A * X * Aᴴ + A * X * Aᴴ + (B * X * Bᴴ + B * X * Bᴴ) := by
  rw [conjTranspose_add,conjTranspose_sub]
  noncomm_ring

theorem trim_square_sub (W X : Sq I) (δ : ℝ) :
    let A := (δ:ℂ) • (1+W)
    let B := ((2:ℝ):ℂ) • (1-W)
    (A + B) * X * (A + B)ᴴ - (A - B) * X * (A - B)ᴴ =
      ((8*δ:ℝ):ℂ) • (X - W * X * Wᴴ) := by
  dsimp only
  simp only [conjTranspose_add,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
    RCLike.star_def,Complex.conj_ofReal,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_add,smul_sub,
    Complex.ofReal_ofNat,Complex.ofReal_mul,map_ofNat]
  module

theorem trim_branch_tr (P : CPMap I J) (A X : Sq I) (hx : IsQuantumState X) :
    (P.apply (A * X * Aᴴ)).trace.re ≤ ‖KCol P * A‖ ^ 2 := by
  rw [P.apply_trace,← column_gram,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.trace_mul_cycle]
  have h := trim_sandwich_trace (KCol P * A) X hx
  simpa only [conjTranspose_mul,Matrix.mul_assoc] using h

theorem trim_polar_bound (P : CPMap I J) (W X : Sq I)
    (hx : IsQuantumState X) {δ : ℝ} (hd : 0 < δ)
    (ha : ‖KCol P * (1+W)‖ ≤ 2) (hb : ‖KCol P * (1-W)‖ ≤ δ) :
    SplitCost (P.apply X - P.apply (W * X * Wᴴ)) (2*δ) := by
  let A := (δ:ℂ) • (1+W)
  let B := ((2:ℝ):ℂ) • (1-W)
  have hA : ‖KCol P * A‖ ≤ 2*δ := by
    unfold A
    rw [Matrix.mul_smul,norm_smul,Complex.norm_of_nonneg hd.le,mul_comm]
    exact mul_le_mul_of_nonneg_right ha hd.le
  have hB : ‖KCol P * B‖ ≤ 2*δ := by
    unfold B
    rw [Matrix.mul_smul,norm_smul,Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  have hp := (trim_branch_tr P A X hx).trans (pow_le_pow_left₀ (norm_nonneg _) hA 2)
  have hq := (trim_branch_tr P B X hx).trans (pow_le_pow_left₀ (norm_nonneg _) hB 2)
  apply split_scale_back (r := 8*δ) (by positivity)
  refine ⟨_,_,P.apply_posSemidef (hx.1.mul_mul_conjTranspose_same (A+B)),
    P.apply_posSemidef (hx.1.mul_mul_conjTranspose_same (A-B)),?_,?_⟩
  · rw [← P.apply_sub,← P.apply_smul,← P.apply_sub]
    exact congrArg P.apply (trim_square_sub W X δ).symm
  rw [← Complex.add_re,← trace_add,← P.apply_add,trim_square_sum]
  simp only [P.apply_add,trace_add,Complex.add_re]
  linarith

end CentralTargetRates
