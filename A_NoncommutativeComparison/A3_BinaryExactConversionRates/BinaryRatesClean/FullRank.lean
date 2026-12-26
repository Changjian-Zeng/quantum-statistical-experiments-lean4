import FullWord

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory ConsumerResolvent
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 950000

theorem full_rank {D : Type} [Fintype D] (u v : D → ℂ)
    (E : Type) [Fintype E] [DecidableEq E] (n : ℕ) :
    (tensorPowerMat (vecMulVec (star u) v ⊗ₖ (1 : Sq E)) n).rank ≤ Fintype.card E ^ n := by
  let U : Matrix (D × E) E ℂ :=
    Matrix.of fun p e => if p.2 = e then star (u p.1) else 0
  let V : Matrix E (D × E) ℂ :=
    Matrix.of fun e q => if e = q.2 then v q.1 else 0
  have e : vecMulVec (star u) v ⊗ₖ (1 : Sq E) = U * V := by
    ext p q : 1
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem p.2 (Finset.mem_univ _)]
    · by_cases eq : p.2 = q.2 <;>
        simp [U,V,kroneckerMap_apply,Matrix.one_apply,eq,vecMulVec_apply]
    · intro k _ neq
      simp [U,Ne.symm neq]
  rw [e]
  change (rect (U*V) n).rank ≤ _
  rw [← rect_mul]
  have h := (Matrix.rank_mul_le_right (rect U n) (rect V n)).trans
    (Matrix.rank_le_card_height (rect V n))
  simpa only [Fintype.card_fun,Fintype.card_fin] using h

end TargetForms
#print axioms TargetForms.full_rank