import HalfChannel

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge JointGrid JointLift Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    {s a b x y : ℝ}

theorem fork_statistic {T : Sq (I × D)} (ht : T.PosSemidef) (ha : 0 ≤ a) (s x : ℝ) :
    statistic s (x • (1 : Sq D)) (a • T) =
      (a*x^2) ^ ((1-s)⁻¹) * statistic s (1 : Sq D) T := by
  have h : (1 : Sq I) ⊗ₖ (x • (1 : Sq D)) = x • (1 : Sq (I × D)) := by
    rw [kronecker_smul, one_kronecker_one]
  rw [statistic, statistic, h, one_kronecker_one, conjTranspose_smul, star_trivial,
    conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]
  rw [show x * x * a = a*x^2 by ring]
  exact powSum_scale ht (by positivity) s

theorem fork_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hu : s < 1)
    (h : Signed s ((a*x^2) ^ ((1-s)⁻¹) + (b*y^2) ^ ((1-s)⁻¹)) 1) :
    Full (forkChannel D ha hb hab) (1 : Sq D)
      (fromBlocks (x • (1 : Sq D)) 0 0 (y • (1 : Sq D))) s 0 := by
  apply (test_iff hu).mpr
  intro I _ _ T ht
  rw [fork_amp_apply, input_form (ht.smul ha) (ht.smul hb), fork_statistic ht ha,
    fork_statistic ht hb, ← add_mul, mul_comm]
  simpa only [mul_one] using h.scale (statistic_nonneg ht s (1 : Sq D))

theorem fork_positive (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hs : 0 < s) (hu : s < 1)
    (hx : 0 < x) (hy : 0 < y) (bound : a*x^2 + b*y^2 ≤ 1) :
    Full (forkChannel D ha hb hab) (1 : Sq D)
      (fromBlocks (x • (1 : Sq D)) 0 0 (y • (1 : Sq D))) s 0 := by
  apply fork_bound ha hb hab hu
  refine ⟨fun _ => ?_, fun h => (hs.not_ge h.le).elim⟩
  have p : 1 ≤ (1-s)⁻¹ := (one_le_inv₀ (sub_pos.mpr hu)).mpr (sub_le_self _ hs.le)
  have u := mul_nonneg ha (pow_pos hx 2).le
  have v := mul_nonneg hb (pow_pos hy 2).le
  exact (Real.add_rpow_le_rpow_add u v p).trans
    (Real.rpow_le_one (add_nonneg u v) bound (zero_le_one.trans p))

theorem fork_negative (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hs : s < 0)
    (_hx : 0 < x) (hy : 0 < y) (bound : 1 ≤ a*x^2) :
    Full (forkChannel D ha hb hab) (1 : Sq D)
      (fromBlocks (x • (1 : Sq D)) 0 0 (y • (1 : Sq D))) s 0 := by
  have hu := hs.trans zero_lt_one
  apply fork_bound ha hb hab hu
  refine ⟨fun h => (hs.not_ge h.le).elim, fun _ => ?_⟩
  exact (Real.one_le_rpow bound (inv_nonneg.mpr (sub_pos.mpr hu).le)).trans
    (le_add_of_nonneg_right (Real.rpow_nonneg (mul_nonneg hb (pow_pos hy 2).le) _))

end SingleSign

#print axioms SingleSign.fork_statistic
#print axioms SingleSign.fork_bound
#print axioms SingleSign.fork_positive
#print axioms SingleSign.fork_negative
