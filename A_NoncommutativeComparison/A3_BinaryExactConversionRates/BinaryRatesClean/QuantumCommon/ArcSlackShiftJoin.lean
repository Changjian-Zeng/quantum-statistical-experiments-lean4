import QuantumCommon.ArcSlackShiftBlocks

/-! Opposite conversions may use unrelated auxiliary spaces. Faithful
auxiliaries can be joined as independent registers in either order. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1100000

variable {I J K L τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    {X : τ → Sq I} {Y : τ → Sq J} {D : τ → Sq K} {E : τ → Sq L} {n m : ℕ}

theorem arcSlackShift_faithful (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (h : indexCovered X Y n m) :
    ∃ (H : Type) (_f : Fintype H) (_d : DecidableEq H) (Z : τ → Sq H),
      (∀ i, State (Z i)) ∧ fixedBlocks X Y Z n m := by
  rcases h with h | ⟨_,_,_,_,hd,hc,h⟩
  · exact ⟨Unit,inferInstance,inferInstance,fun _ => 1,fun _ => ⟨PosDef.one,by simp⟩,
      exact_kron h (exact_id (fun _ => (1 : Sq Unit)))⟩
  obtain ⟨H,f,d,_,Z,hz,_,hZ⟩ := index_common_reduce u hd hc
  exact ⟨H,f,d,Z,hz,hZ (fun i => ⟨(hx i).1.posSemidef,(hx i).2⟩)
    (indexState_supported hx) (fun i => ⟨(hy i).1.posSemidef,(hy i).2⟩) h⟩

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] in
private theorem arcSlackShift_assoc (A : Sq I) (B : Sq K) (C : Sq L) :
    ((A ⊗ₖ B) ⊗ₖ C).submatrix (Equiv.prodAssoc I K L).symm (Equiv.prodAssoc I K L).symm =
      A ⊗ₖ (B ⊗ₖ C) := by
  ext ⟨i,k,l⟩ ⟨i',k',l'⟩
  exact mul_assoc _ _ _

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] in
private theorem arcSlackShift_swap (A : Sq I) (B : Sq K) (C : Sq L) :
    (A ⊗ₖ (B ⊗ₖ C)).submatrix ((Equiv.refl I).prodCongr (Equiv.prodComm L K))
      ((Equiv.refl I).prodCongr (Equiv.prodComm L K)) = A ⊗ₖ (C ⊗ₖ B) := by
  ext ⟨i,l,k⟩ ⟨i',l',k'⟩
  exact congrArg (A i i' * ·) (mul_comm (B k k') (C l l'))

theorem arcSlackShift_aux (h : fixedBlocks X Y D n m) (F : τ → Sq L) :
    fixedBlocks X Y (fun i => D i ⊗ₖ F i) n m := by
  have h' := (common_relabel_iff (Equiv.prodAssoc (Fin n → I) K L).symm
    (Equiv.prodAssoc (Fin m → J) K L).symm
    (fun i => (tensorPowerMat (X i) n ⊗ₖ D i) ⊗ₖ F i)
    (fun i => (tensorPowerMat (Y i) m ⊗ₖ D i) ⊗ₖ F i)).mp (exact_kron h (exact_id F))
  simpa only [fixedBlocks,Exact,arcSlackShift_assoc] using h'

theorem arcSlackShift_join (h : fixedBlocks X Y D n m) (g : fixedBlocks Y X E m n) :
    fixedBlocks X Y (fun i => D i ⊗ₖ E i) n m ∧ fixedBlocks Y X (fun i => D i ⊗ₖ E i) m n := by
  refine ⟨arcSlackShift_aux h E,?_⟩
  have h' := (common_relabel_iff ((Equiv.refl (Fin m → J)).prodCongr (Equiv.prodComm K L))
    ((Equiv.refl (Fin n → I)).prodCongr (Equiv.prodComm K L))
    (fun i => tensorPowerMat (Y i) m ⊗ₖ (E i ⊗ₖ D i))
    (fun i => tensorPowerMat (X i) n ⊗ₖ (E i ⊗ₖ D i))).mp (arcSlackShift_aux g D)
  simpa only [fixedBlocks,Exact,arcSlackShift_swap] using h'

end QuantumCommon
