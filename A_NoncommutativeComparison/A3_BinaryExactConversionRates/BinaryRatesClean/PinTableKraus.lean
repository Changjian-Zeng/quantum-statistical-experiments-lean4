import PinTableMatrix

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C D F P Q R : Sq I} {U V W : Sq (I × I)} {a b c : ℝ}

def unravel (U : Sq (I × I)) (j : I × I) : Sq I := of fun a b => U (a,b) j

theorem unfold_tile (U : Sq (I × I)) (j : I × I) (A B : Sq I) :
    unravel (tile A B * U) j = A * unravel U j * B := by
  ext a b : 1
  simp only [unravel,of_apply,tile,Matrix.mul_apply,Fintype.sum_prod_type,
    kronecker_apply,transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem test_apply (U : Sq (I × I)) (A B : Sq I) :
    test (U * Uᴴ) A B = (A * diffApply (unravel U) B).trace.re := by
  rw [test,Matrix.trace_mul_cycle,diffApply,Matrix.mul_sum,Matrix.trace_sum]
  congr 1
  have e (X : Sq (I × I)) : (X * Uᴴ).trace =
      ∑ j, (unravel X j * (unravel U j)ᴴ).trace := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,unravel,of_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type]
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  rw [unfold_tile]
  simp only [Matrix.mul_assoc]

theorem test_adjoint (U : Sq (I × I)) (A B : Sq I) :
    test (U * Uᴴ) A B = (B * diffAdj (unravel U) A).trace.re := by
  rw [test_apply,← diffAdj_trace,Matrix.trace_mul_comm]

theorem test_scale (U : Sq (I × I)) (a : ℝ) (A B : Sq I) :
    test (a • U) A B = a * test U A B := by
  rw [test,test,Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]

theorem test_add (U V : Sq (I × I)) (A B : Sq I) :
    test (U+V) A B = test U A B + test V A B := by
  rw [test,test,test,Matrix.add_mul,Matrix.trace_add,Complex.add_re]

theorem test_bound (hp : P.PosSemidef) (hq : Q.PosSemidef) (hb : B.PosSemidef)
    (h : U * Uᴴ ≤ a • tile P Q) :
    diffApply (unravel U) B ≤ (a*(B*Q).trace.re) • P := by
  apply trace_order (diffApply_pos _ hb).isHermitian (hp.isHermitian.smul (by simp [IsSelfAdjoint]))
  intro T ht
  have t := test_mono ht hb h
  rw [test_apply,test_scale,test_tile hq hb] at t
  rw [Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
  exact t.trans_eq (by ring)

theorem adj_bound (hp : P.PosSemidef) (hq : Q.PosSemidef) (ha : A.PosSemidef)
    (h : U * Uᴴ ≤ a • tile P Q) :
    diffAdj (unravel U) A ≤ (a*(A*P).trace.re) • Q := by
  apply trace_order (diffAdj_pos _ ha).isHermitian (hq.isHermitian.smul (by simp [IsSelfAdjoint]))
  intro T ht
  have t := test_mono ha ht h
  rw [test_adjoint,test_scale,test_tile hq ht] at t
  rw [Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
  exact t.trans_eq (by ring)

end StateWindow
#print axioms StateWindow.unravel
#print axioms StateWindow.unfold_tile
#print axioms StateWindow.test_apply
#print axioms StateWindow.test_adjoint
#print axioms StateWindow.test_scale
#print axioms StateWindow.test_add
#print axioms StateWindow.test_bound
#print axioms StateWindow.adj_bound
