import NcLiftTrace

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m : ℕ} {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]


omit [DecidableEq O] [Fintype I] [DecidableEq I] in
theorem tr_extend_tensor (h : U) (F : Fin m → Sq (U × U)) (R : Matrix (O × O) (I × I) ℂ)
    (x : OpIndex m (U ⊕ Q) I) :
    TrAt (ExtendSlots (LiftSlot Q h) (SuperTensor F R)) x =
      ∑ y : Fin m → U × U, TrAt (SuperTensor F R) (y,x.2) * ∏ j, PullK h (x.1 j) (y j) := by
  rw [extend_tensor,tr_tensor]
  simp only [tr_lift_slot,tr_tensor,Fintype.prod_sum,prod_mul_distrib,mul_sum]
  simp only [← mul_sum,mul_assoc]

theorem tr_extend (h : U) (X : Super m U I O) (x : OpIndex m (U ⊕ Q) I) :
    TrAt (ExtendSlots (LiftSlot Q h) X) x =
      ∑ y : Fin m → U × U, TrAt X (y,x.2) * ∏ j, PullK h (x.1 j) (y j) := by
  let E := ExtendMap m I O (LiftSlot Q h)
  change TrAt (E X) x = _
  rw [← basis_atom_sum X, map_sum]
  dsimp only
  simp only [map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_comm]
  conv_rhs =>
    enter [2,y]
    rw [sum_comm,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [← mul_sum,mul_assoc]
  let a := basisAtom z.1 z.2
  exact congrArg (X z.1 z.2 * ·) (tr_extend_tensor h (fun j => LetterMat (a.1 j))
    (Matrix.single a.2.1 a.2.2 1) x)

end NoncommutingTargetRates
