import AcrossSum

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge JointGrid JointLift Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    {s a b : ℝ}

def halfFork (D : Type) [Fintype D] [DecidableEq D] : CPTPMap D (D ⊕ D) :=
  forkChannel D (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)

theorem half_statistic {T : Sq (I × D)} (ht : T.PosSemidef) (s c : ℝ) :
    statistic s (c • (1 : Sq D)) ((1/2 : ℝ) • T) =
      (c^2 / 2) ^ ((1-s)⁻¹) * statistic s (1 : Sq D) T := by
  have h : (1 : Sq I) ⊗ₖ (c • (1 : Sq D)) = c • (1 : Sq (I × D)) := by
    rw [kronecker_smul, one_kronecker_one]
  rw [statistic, statistic, h, one_kronecker_one, conjTranspose_smul, star_trivial,
    conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]
  rw [show c * c * (1/2) = c^2 / 2 by ring]
  exact powSum_scale ht (by positivity) s

theorem half_negative (hs : s < 0) (ha : 0 < a) (hb : 0 < b)
    (h : 2 ≤ a^2 ∨ 2 ≤ b^2) :
    Full (halfFork D) (1 : Sq D)
      (fromBlocks (a • (1 : Sq D)) 0 0 (b • (1 : Sq D))) s 0 := by
  have hu := hs.trans zero_lt_one
  apply (test_iff hu).mpr
  intro I _ _ T ht
  have ht' := ht.smul (by norm_num : 0 ≤ (1/2 : ℝ))
  rw [halfFork, fork_amp_apply, input_form ht' ht', half_statistic ht, half_statistic ht,
    ← add_mul]
  refine ⟨fun hp => (not_lt_of_ge hs.le hp).elim, fun _ => ?_⟩
  have branch {c : ℝ} (hc : 2 ≤ c^2) : 1 ≤ (c^2 / 2) ^ ((1-s)⁻¹) :=
    Real.one_le_rpow (by linarith) (inv_nonneg.mpr (sub_nonneg.mpr hu.le))
  apply le_mul_of_one_le_left (statistic_nonneg ht _ _)
  rcases h with h|h
  · exact (branch h).trans (le_add_of_nonneg_right
      (Real.rpow_nonneg (by positivity : 0 ≤ b^2 / 2) _))
  · exact (branch h).trans (le_add_of_nonneg_left
      (Real.rpow_nonneg (by positivity : 0 ≤ a^2 / 2) _))

theorem half_plain (hu : s < 1) :
    Full (halfFork D) (1 : Sq D)
      (fromBlocks (exp (-s * log (1/2) / 2) • (1 : Sq D)) 0 0
        (exp (-s * log (1/2) / 2) • (1 : Sq D))) s 0 := by
  have hp : 0 < (1/2 : ℝ) := by norm_num
  have eq : exp (-s * log (1/2) / 2) = (1/2 : ℝ) ^ (-s/2) := by
    rw [Real.rpow_def_of_pos hp]
    congr 1
    ring
  rw [eq]
  exact full_fork hp hp (by norm_num) hu _

end SingleSign
#print axioms SingleSign.halfFork
#print axioms SingleSign.half_statistic
#print axioms SingleSign.half_negative
#print axioms SingleSign.half_plain
