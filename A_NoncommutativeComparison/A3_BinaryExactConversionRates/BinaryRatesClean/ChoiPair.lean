import ChoiTrace
import TracePositive

noncomputable section
namespace ArcOrder
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open CircleRead ArcForms PeakForms SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

open scoped Kronecker Matrix.Norms.L2Operator

def score (T : Fin 2 → Sq O) (B : Fin 2 → Sq O) := ∑ i, (T i * B i).trace.re

def testSum (Z : Fin 2 → Sq I) (p : Fin 2 → ℝ) (T : Fin 2 → Sq O) : Sq (I × O) :=
  ∑ i, (p i : ℂ) • ((Z i)ᵀ ⊗ₖ T i)

omit [DecidableEq I] [DecidableEq O] in
theorem sum_trace (Z : Fin 2 → Sq I) (p : Fin 2 → ℝ) (T : Fin 2 → Sq O) (C : Sq (I × O)) :
    (testSum Z p T * C).trace.re = score T (fun i => (p i:ℂ) • linearOfChoi C (Z i)) := by
  simp only [testSum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Matrix.smul_mul,
    Matrix.trace_smul, top_trace, Matrix.mul_smul, score]

omit [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] in
theorem sum_hermitian (hz : ∀ i, (Z i).PosSemidef) (p : Fin 2 → ℝ)
    {T : Fin 2 → Sq O} (ht : ∀ i, (T i).PosSemidef) :
    (testSum Z p T).IsHermitian := by
  unfold Matrix.IsHermitian testSum
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (kronecker_hermitian (hz i).1.transpose (ht i).1).smul (by simp [IsSelfAdjoint])

theorem joint_score (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O)
    (p : Fin 2 → ℝ) (T : Fin 2 → Sq O) (H : Sq I) (C : Sq (I × O)) :
    (H * (leftSum C - 1)).trace.re +
      score T (fun i => (p i:ℂ) • linearOfChoi C (Z i) - B i) =
      ((H ⊗ₖ (1 : Sq O) + testSum Z p T) * C).trace.re - (H.trace.re + score T B) := by
  rw [add_mul, Matrix.trace_add, Complex.add_re, left_trace, sum_trace]
  simp only [score, mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib]
  ring

end ArcOrder
#print axioms ArcOrder.score
#print axioms ArcOrder.testSum
#print axioms ArcOrder.sum_trace
#print axioms ArcOrder.sum_hermitian
#print axioms ArcOrder.joint_score
