import QuantumCommon.IndexOrderParitySupport

/-! With an auxiliary coordinate k the hypothesis k has probability zero.
One involution then flips the other two likelihoods simultaneously. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 750000

private def indexParityTwist (k : Fin 3) (x : Fin 4) : Fin 4 :=
  ![![1,0,3,2],![2,3,0,1],![3,2,1,0]] k x

private theorem indexParity_twice (k : Fin 3) (x : Fin 4) :
    indexParityTwist k (indexParityTwist k x) = x := by
  fin_cases k <;> fin_cases x <;> rfl

private def indexParityControl : Equiv.Perm (Fin 4 × Fin 3) where
  toFun p := (indexParityTwist p.2 p.1,p.2)
  invFun p := (indexParityTwist p.2 p.1,p.2)
  left_inv p := Prod.ext (indexParity_twice p.2 p.1) rfl
  right_inv p := Prod.ext (indexParity_twice p.2 p.1) rfl

private theorem indexParity_law (i : Fin 3) (p : Fin 4 × Fin 3) :
    indexParityP i (indexParityControl p).1 * indexParityR i (indexParityControl p).2 =
      indexParityQ i p.1 * indexParityR i p.2 := by
  rcases p with ⟨x,k⟩
  change indexParityP i (indexParityTwist k x) * indexParityR i k =
    indexParityQ i x * indexParityR i k
  fin_cases i <;> fin_cases k <;> fin_cases x <;>
    norm_num [indexParityP,indexParityQ,indexParityR,indexParityTwist]

private theorem indexParity_flip (i : Fin 3) :
    (indexParityX i ⊗ₖ indexParityD i).submatrix indexParityControl indexParityControl =
      indexParityY i ⊗ₖ indexParityD i := by
  unfold indexParityX indexParityY indexParityD
  rw [diagonal_kronecker_diagonal,diagonal_kronecker_diagonal,submatrix_diagonal_equiv]
  apply congrArg diagonal
  funext p
  simp only [Function.comp_apply,← Complex.ofReal_mul,indexParity_law]

theorem indexParity_channel :
    ∃ T : CPTPMap ((Fin 1 → Fin 4) × Fin 3) ((Fin 1 → Fin 4) × Fin 3),
      (∀ i, T.apply (tensorPowerMat (indexParityX i) 1 ⊗ₖ indexParityD i) =
        tensorPowerMat (indexParityY i) 1 ⊗ₖ indexParityD i) ∧
      (∀ i, T.apply (tensorPowerMat (indexParityY i) 1 ⊗ₖ indexParityD i) =
        tensorPowerMat (indexParityX i) 1 ⊗ₖ indexParityD i) :=
  indexOrder_involution_channel indexParityX indexParityY indexParityD indexParityControl
    (fun p => Prod.ext (indexParity_twice p.2 p.1) rfl) indexParity_flip

theorem indexParity_forward : fixedBlocks indexParityX indexParityY indexParityD 1 1 := by
  obtain ⟨T,h,_⟩ := indexParity_channel
  exact ⟨T,h⟩

theorem indexParity_reverse : fixedBlocks indexParityY indexParityX indexParityD 1 1 := by
  obtain ⟨T,_,h⟩ := indexParity_channel
  exact ⟨T,h⟩

end QuantumCommon
