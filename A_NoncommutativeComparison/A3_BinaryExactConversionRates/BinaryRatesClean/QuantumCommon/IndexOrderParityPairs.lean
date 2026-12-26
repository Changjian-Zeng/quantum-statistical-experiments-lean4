import QuantumCommon.IndexOrderParityBlock

/-! Every two-row restriction is equivalent by an ordinary permutation.
Even the auxiliary has a shared support direction on every such restriction. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 650000

private theorem indexParity_omit (i j : Fin 3) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> decide

private theorem indexParity_mem (i k : Fin 3) (h : i ≠ k) :
    Pi.single k 1 ∈ LinearMap.range (indexParityD i).mulVecLin := by
  refine ⟨Pi.single k 2,?_⟩
  change indexParityD i *ᵥ Pi.single k 2 = Pi.single k 1
  funext j
  rw [indexParityD,mulVec_diagonal]
  by_cases he : j = k
  · subst j
    norm_num [indexParityR,h]
  · simp [Pi.single_eq_of_ne he]

theorem indexParity_shared (i j : Fin 3) : SharedRange (indexParityD i) (indexParityD j) := by
  obtain ⟨k,hi,hj⟩ := indexParity_omit i j
  refine ⟨Pi.single k 1,?_,indexParity_mem i k hi,indexParity_mem j k hj⟩
  intro h
  simpa using congrFun h k

private def indexParityPerm (k : Fin 3) : Equiv.Perm (Fin 4) :=
  if k = 0 then (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  else if k = 1 then (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  else (Equiv.swap 0 3).trans (Equiv.swap 1 2)

private theorem indexParityPerm_inv (k : Fin 3) : Function.Involutive (indexParityPerm k) := by
  intro x
  fin_cases k <;> fin_cases x <;> decide

private theorem indexParityPerm_rows (k i : Fin 3) (h : i ≠ k) :
    (indexParityX i).submatrix (indexParityPerm k) (indexParityPerm k) = indexParityY i := by
  rw [indexParityX,indexParityY,submatrix_diagonal_equiv]
  apply congrArg diagonal
  funext x
  apply congrArg Complex.ofReal
  change indexParityP i (indexParityPerm k x) = indexParityQ i x
  fin_cases i <;> fin_cases k <;> first
    | exact (h rfl).elim
    | fin_cases x <;> norm_num [indexParityP,indexParityQ,indexParityPerm,Equiv.swap_apply_def]

/-- After deleting any one row the same ordinary channel works in both directions. -/
theorem indexParity_face (k : Fin 3) :
    ∃ T : CPTPMap (Fin 4) (Fin 4), ∀ i, i ≠ k →
      T.apply (indexParityX i) = indexParityY i ∧ T.apply (indexParityY i) = indexParityX i := by
  let T := relabel (Equiv.refl _) (indexParityPerm k) (CPTPMap.id (Fin 4))
  have he (A : Sq (Fin 4)) : T.apply A = A.submatrix (indexParityPerm k) (indexParityPerm k) := by
    simpa [T] using relabel_apply (Equiv.refl _) (indexParityPerm k) (CPTPMap.id _) A
  refine ⟨T,fun i hi => ⟨(he _).trans (indexParityPerm_rows k i hi),?_⟩⟩
  rw [he,← indexParityPerm_rows k i hi]
  ext x y
  simp only [submatrix_apply]
  rw [indexParityPerm_inv k x,indexParityPerm_inv k y]

theorem indexParity_pairs (i j : Fin 3) :
    ∃ T : CPTPMap (Fin 4) (Fin 4), T.apply (indexParityX i) = indexParityY i ∧
      T.apply (indexParityX j) = indexParityY j ∧ T.apply (indexParityY i) = indexParityX i ∧
      T.apply (indexParityY j) = indexParityX j := by
  obtain ⟨k,hi,hj⟩ := indexParity_omit i j
  obtain ⟨T,hT⟩ := indexParity_face k
  exact ⟨T,(hT i hi).1,(hT j hj).1,(hT i hi).2,(hT j hj).2⟩

end QuantumCommon
