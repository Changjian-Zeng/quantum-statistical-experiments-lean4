import ReadingConclusion
import ContractChannel

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid JointLift WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I D : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    {K L : Sq D} {s : ℝ}

theorem branch_weight (Y K : Sq D) (T : Sq (I × D)) (s : ℝ) :
    statistic s Y (((1:Sq I) ⊗ₖ K)*T*((1:Sq I) ⊗ₖ K)ᴴ) = statistic s (Y*K) T := by
  have e : (1:Sq I) ⊗ₖ (Y*K) = ((1:Sq I) ⊗ₖ Y)*((1:Sq I) ⊗ₖ K) := by
    rw [← mul_kronecker_mul,Matrix.one_mul]
  simp only [statistic,e,conjTranspose_mul,Matrix.mul_assoc]

theorem branch_statistic (h : Kᴴ*K + Lᴴ*L = 1) (Y Z : Sq D)
    {T : Sq (I × D)} (ht : T.PosSemidef) :
    statistic s (fromBlocks Y 0 0 Z) ((amp I (SingleSign.contractChannel K L h)).apply T) =
      statistic s (Y*K) T + statistic s (Z*L) T := by
  rw [SingleSign.contract_amp,input_form (ht.mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ K))
    (ht.mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ L)),branch_weight,branch_weight]

theorem branch_test_iff (h : Kᴴ*K + Lᴴ*L = 1) (hu : s < 1) (X Y Z : Sq D) :
    Full (SingleSign.contractChannel K L h) X (fromBlocks Y 0 0 Z) s 0 ↔
    ∀ (I : Type) [Fintype I] [DecidableEq I] (T : Sq (I × D)), T.PosSemidef →
      Signed s (statistic s (Y*K) T + statistic s (Z*L) T) (statistic s X T) := by
  rw [test_iff hu]
  refine forall_congr' fun I => forall_congr' fun fi => forall_congr' fun di =>
    forall_congr' fun T => forall_congr' fun ht => ?_
  rw [branch_statistic h Y Z ht]

end CongruentForms
#print axioms CongruentForms.branch_weight
#print axioms CongruentForms.branch_statistic
#print axioms CongruentForms.branch_test_iff
