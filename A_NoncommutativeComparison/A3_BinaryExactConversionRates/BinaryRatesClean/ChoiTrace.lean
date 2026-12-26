import LeftSum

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

omit [DecidableEq I] in
theorem left_trace (C : Sq (I × O)) (A : Sq I) :
    ((A ⊗ₖ (1 : Sq O)) * C).trace = (A * leftSum C).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, leftSum, of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

omit [DecidableEq I] [DecidableEq O] in
theorem top_trace (C : Sq (I × O)) (A : Sq I) (T : Sq O) :
    ((Aᵀ ⊗ₖ T) * C).trace = (T * linearOfChoi C A).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    transpose_apply]
  change _ = ∑ j, ∑ k, T j k * ∑ b, ∑ a, A b a * C (b,k) (a,j)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I))
    (t := (Finset.univ : Finset O))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

end ArcOrder
#print axioms ArcOrder.left_trace
#print axioms ArcOrder.top_trace
