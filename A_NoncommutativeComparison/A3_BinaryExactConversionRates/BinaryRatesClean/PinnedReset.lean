import LiftLaws

noncomputable section

namespace PinnedRates

open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid JointLift Real
open scoped MatrixOrder ComplexOrder Kronecker

def ResetFactor (s a b r C : ℝ) : Prop :=
  let p : ℝ := (1-s)⁻¹
  Signed s ((exp b) ^ (1-p) * (1/(1+C)) ^ p + (C * exp r) ^ (1-p) * (C/(1+C)) ^ p)
    ((exp a + C) ^ (1-p))

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    {a b r C s : ℝ}

theorem reset_scale (ha : 0 < a) (hu : s < 1)
    (X : Sq D) {T : Sq (I × D)} (ht : T.PosSemidef) :
    statistic s (weight a s X) T = a ^ (1 - (1-s)⁻¹) * statistic s X T := by
  have p := ht.mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ X)
  rw [statistic_scale ha hu X ht, powSum_scale p (inv_nonneg.mpr ha.le),
    inv_rpow ha.le, rpow_sub ha, rpow_one, div_eq_mul_inv, mul_assoc a]
  rfl

theorem reset_part (ha : 0 < a) (hb : 0 ≤ b) (hu : s < 1)
    (X : Sq D) {T : Sq (I × D)} (ht : T.PosSemidef) :
    statistic s (weight a s X) (b • T) =
      (a ^ (1 - (1-s)⁻¹) * b ^ ((1-s)⁻¹)) * statistic s X T := by
  have p := ht.mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ X)
  rw [reset_scale ha hu X (ht.smul hb), statistic, Matrix.mul_smul,
    Matrix.smul_mul, powSum_scale p hb, mul_assoc (a ^ (1 - (1-s)⁻¹))]
  rfl

theorem reset_fork (hc : 0 < C) (hu : s < 1)
    (f : ResetFactor s a b r C) (X : Sq D)
    (p : 0 ≤ 1 / (1 + C)) (q : 0 ≤ C / (1 + C)) (eq : 1/(1+C) + C/(1+C) = 1) :
    Full (forkChannel D p q eq) (weight (exp a+C) s X)
      (fromBlocks (weight (exp b) s X) 0 0 (weight (C * exp r) s X)) s 0 := by
  apply (test_iff hu).mpr
  intro I _ _ T ht
  rw [fork_amp_apply, input_form (ht.smul p) (ht.smul q),
    reset_part (exp_pos b) p hu X ht, reset_part (mul_pos hc (exp_pos r)) q hu X ht,
    reset_scale (add_pos (exp_pos a) hc) hu X ht, ← add_mul,
    mul_comm _ (statistic s X T), mul_comm _ (statistic s X T)]
  exact Signed.scale f (statistic_nonneg ht s X)

end PinnedRates

#print axioms PinnedRates.ResetFactor
#print axioms PinnedRates.reset_scale
#print axioms PinnedRates.reset_part
#print axioms PinnedRates.reset_fork

