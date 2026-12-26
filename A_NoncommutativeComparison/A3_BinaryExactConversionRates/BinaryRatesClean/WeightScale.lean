import MixPower
import SplitTest

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert RegularBridge WindowBridge JointGrid Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {s a b : ℝ}

def weight (a s : ℝ) (X : Sq D) : Sq D := (a ^ (-s/2) : ℝ) • X

omit [Fintype D] [DecidableEq D] in
theorem weight_mul (ha : 0 < a) (hb : 0 < b) (s : ℝ) (X : Sq D) :
    weight a s (weight b s X) = weight (a*b) s X := by
  simp only [weight, smul_smul, mul_rpow ha.le hb.le]

omit [Fintype D] [DecidableEq D] in
theorem weight_one (s : ℝ) (X : Sq D) : weight 1 s X = X := by
  simp only [weight, one_rpow, one_smul]

theorem statistic_scale (ha : 0 < a) (hu : s < 1) (X : Sq D) {T : Sq (I × D)}
    (ht : T.PosSemidef) :
    statistic s (weight a s X) T =
      a * powSum s (a⁻¹ • (((1:Sq I) ⊗ₖ X) * T * ((1:Sq I) ⊗ₖ X)ᴴ)) := by
  let U := (1:Sq I) ⊗ₖ X
  have e : (1:Sq I) ⊗ₖ weight a s X = (a ^ (-s/2) : ℝ) • U := by
    ext ⟨i,k⟩ ⟨j,l⟩ : 1
    simp only [U, weight, kronecker_apply, Matrix.smul_apply, mul_smul_comm]
  have h := ht.mul_mul_conjTranspose_same U
  have c : (a ^ (-s/2) : ℝ) * a ^ (-s/2) = a ^ (-s) := by
    rw [← rpow_add ha, show -s/2 + -s/2 = -s by ring]
  have d : (a ^ (-s) : ℝ) ^ ((1-s)⁻¹) = a * (a⁻¹ ^ ((1-s)⁻¹)) := by
    rw [← rpow_mul ha.le, inv_rpow ha.le, ← rpow_neg ha.le]
    have k : -s * (1-s)⁻¹ = 1 + -(1-s)⁻¹ := by
      field_simp [(sub_pos.mpr hu).ne']
      ring
    rw [k, rpow_add ha, rpow_one]
  rw [statistic, e, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, c, powSum_scale h (rpow_nonneg ha.le _),
    powSum_scale h (inv_nonneg.mpr ha.le), d, mul_assoc]

theorem statistic_fork (ha : 0 < a) (hu : s < 1) (X : Sq D) {T : Sq (I × D)}
    (ht : T.PosSemidef) :
    statistic s (weight a s X) (a • T) = a * statistic s X T := by
  rw [statistic_scale ha hu X (ht.smul ha.le), Matrix.mul_smul, Matrix.smul_mul,
    inv_smul_smul₀ ha.ne']
  rfl

end JointLift

#print axioms JointLift.weight
#print axioms JointLift.weight_mul
#print axioms JointLift.weight_one
#print axioms JointLift.statistic_scale
#print axioms JointLift.statistic_fork
