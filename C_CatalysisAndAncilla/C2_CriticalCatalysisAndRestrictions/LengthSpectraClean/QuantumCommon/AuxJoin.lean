import QuantumCommon.Reuse

/-! The product of two faithful auxiliary systems supports both families
of exact block conversions. The same product is used at all lengths. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker MatrixOrder ComplexOrder

variable {h a b c d : ℕ}

private def auxFirst (ι : Type) (c d : ℕ) :
    (ι × Fin (c*d)) ≃ ((ι × Fin c) × Fin d) :=
  ((Equiv.refl ι).prodCongr finProdFinEquiv.symm).trans (Equiv.prodAssoc ι _ _).symm

private def auxLast (ι : Type) (c d : ℕ) :
    (ι × Fin (c*d)) ≃ ((ι × Fin d) × Fin c) :=
  ((Equiv.refl ι).prodCongr (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))).trans
    (Equiv.prodAssoc ι _ _).symm

private def auxMatrix (B : Matrix (Fin c) (Fin c) ℂ) (C : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (c*d)) (Fin (c*d)) ℂ :=
  (B ⊗ₖ C).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

private theorem auxFirst_eq {ι : Type} (A : Matrix ι ι ℂ)
    (B : Matrix (Fin c) (Fin c) ℂ) (C : Matrix (Fin d) (Fin d) ℂ) :
    ((A ⊗ₖ B) ⊗ₖ C).submatrix (auxFirst ι c d) (auxFirst ι c d) =
      A ⊗ₖ auxMatrix B C := by
  ext x y
  simp [auxMatrix, auxFirst, kroneckerMap_apply, mul_assoc]

private theorem auxLast_eq {ι : Type} (A : Matrix ι ι ℂ)
    (B : Matrix (Fin c) (Fin c) ℂ) (C : Matrix (Fin d) (Fin d) ℂ) :
    ((A ⊗ₖ C) ⊗ₖ B).submatrix (auxLast ι c d) (auxLast ι c d) =
      A ⊗ₖ auxMatrix B C := by
  ext x y
  simp [auxMatrix, auxLast, kroneckerMap_apply, mul_left_comm, mul_comm]

private theorem auxMatrix_faithful {B : Matrix (Fin c) (Fin c) ℂ}
    {C : Matrix (Fin d) (Fin d) ℂ} (hb : IsFaithfulState B) (hc : IsFaithfulState C) :
    IsFaithfulState (auxMatrix B C) := by
  let e : Fin (c*d) ≃ Fin c × Fin d := finProdFinEquiv.symm
  refine ⟨(hb.1.kronecker hc.1).submatrix e.injective, ?_⟩
  have ht : (auxMatrix B C).trace = (B ⊗ₖ C).trace :=
    e.sum_comp (fun i => (B ⊗ₖ C) i i)
  rw [ht, trace_kronecker, hb.2, hc.2, one_mul]

theorem aux_join_product (X : Fin h → Matrix (Fin a) (Fin a) ℂ)
    (Y : Fin h → Matrix (Fin b) (Fin b) ℂ) (K : Fin h → Matrix (Fin c) (Fin c) ℂ)
    (J : Fin h → Matrix (Fin d) (Fin d) ℂ) (hk : FaithfulAux K) (hj : FaithfulAux J) :
    ∃ L : Fin h → Matrix (Fin (c*d)) (Fin (c*d)) ℂ, FaithfulAux L ∧
      ∀ n m, fixedBlocks X Y K n m ∨ fixedBlocks X Y J n m → fixedBlocks X Y L n m := by
  refine ⟨fun i => auxMatrix (K i) (J i),
    ⟨Nat.mul_pos hk.1 hj.1, fun i => auxMatrix_faithful (hk.2 i) (hj.2 i)⟩, ?_⟩
  rintro n m (g | g)
  · obtain ⟨Φ, hΦ⟩ := exact_kron g (exact_id J)
    refine ⟨relabel (auxFirst _ c d) (auxFirst _ c d) Φ, fun i => ?_⟩
    dsimp only at hΦ ⊢
    rw [← auxFirst_eq, relabel_apply, hΦ i, auxFirst_eq]
  · obtain ⟨Φ, hΦ⟩ := exact_kron g (exact_id K)
    refine ⟨relabel (auxLast _ c d) (auxLast _ c d) Φ, fun i => ?_⟩
    dsimp only at hΦ ⊢
    rw [← auxLast_eq, relabel_apply, hΦ i, auxLast_eq]

theorem aux_join (X : Fin h → Matrix (Fin a) (Fin a) ℂ)
    (Y : Fin h → Matrix (Fin b) (Fin b) ℂ) (K : Fin h → Matrix (Fin c) (Fin c) ℂ)
    (J : Fin h → Matrix (Fin d) (Fin d) ℂ) (hk : FaithfulAux K) (hj : FaithfulAux J) :
    ∃ e : ℕ, ∃ L : Fin h → Matrix (Fin e) (Fin e) ℂ, FaithfulAux L ∧
      ∀ n m, fixedBlocks X Y K n m ∨ fixedBlocks X Y J n m → fixedBlocks X Y L n m :=
  ⟨c*d, aux_join_product X Y K J hk hj⟩

end QuantumCommon

