import QuantumCommon.IndexOrderScale
import QuantumCommon.IndexOrderAllPairs

/-! One controlled permutation exchanges the two parity experiments
for every value of the parameter, with a fixed three-letter auxiliary. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 750000

private def indexScaleTwist (k : Fin 3) (x : Fin 4) : Fin 4 :=
  ![![1,0,3,2],![2,3,0,1],![3,2,1,0]] k x

private theorem indexScale_twice (k : Fin 3) (x : Fin 4) :
    indexScaleTwist k (indexScaleTwist k x) = x := by
  fin_cases k <;> fin_cases x <;> rfl

private def indexScaleControl : Equiv.Perm (Fin 4 × Fin 3) where
  toFun p := (indexScaleTwist p.2 p.1,p.2)
  invFun p := (indexScaleTwist p.2 p.1,p.2)
  left_inv p := Prod.ext (indexScale_twice p.2 p.1) rfl
  right_inv p := Prod.ext (indexScale_twice p.2 p.1) rfl

variable (t : ℝ)

private theorem indexScale_law (i : Fin 3) (p : Fin 4 × Fin 3) :
    indexScaleP t i (indexScaleControl p).1 * indexParityR i (indexScaleControl p).2 =
      indexScaleQ t i p.1 * indexParityR i p.2 := by
  rcases p with ⟨x,k⟩
  change indexScaleP t i (indexScaleTwist k x) * indexParityR i k =
    indexScaleQ t i x * indexParityR i k
  fin_cases i <;> fin_cases k <;> fin_cases x <;>
    norm_num [indexScaleP,indexScaleQ,indexParityR,indexScaleTwist]

private theorem indexScale_flip (i : Fin 3) :
    ((indexScaleX t) i ⊗ₖ indexParityD i).submatrix indexScaleControl indexScaleControl =
      (indexScaleY t) i ⊗ₖ indexParityD i := by
  unfold indexScaleX indexScaleY indexParityD
  rw [diagonal_kronecker_diagonal,diagonal_kronecker_diagonal,submatrix_diagonal_equiv]
  apply congrArg diagonal
  funext p
  simp only [Function.comp_apply,← Complex.ofReal_mul,indexScale_law]

theorem indexScale_channel :
    ∃ T : CPTPMap ((Fin 1 → Fin 4) × Fin 3) ((Fin 1 → Fin 4) × Fin 3),
      (∀ i, T.apply (tensorPowerMat ((indexScaleX t) i) 1 ⊗ₖ indexParityD i) =
        tensorPowerMat ((indexScaleY t) i) 1 ⊗ₖ indexParityD i) ∧
      (∀ i, T.apply (tensorPowerMat ((indexScaleY t) i) 1 ⊗ₖ indexParityD i) =
        tensorPowerMat ((indexScaleX t) i) 1 ⊗ₖ indexParityD i) :=
  indexOrder_involution_channel (indexScaleX t) (indexScaleY t) indexParityD indexScaleControl
    (fun p => Prod.ext (indexScale_twice p.2 p.1) rfl) (indexScale_flip t)

theorem indexScale_forward : fixedBlocks (indexScaleX t) (indexScaleY t) indexParityD 1 1 := by
  obtain ⟨T,h,_⟩ := indexScale_channel t
  exact ⟨T,h⟩

theorem indexScale_reverse : fixedBlocks (indexScaleY t) (indexScaleX t) indexParityD 1 1 := by
  obtain ⟨T,_,h⟩ := indexScale_channel t
  exact ⟨T,h⟩

variable {t}

theorem indexScale_all_forward (_ht : t ∈ Set.Ioo (0:ℝ) 1) :
    indexAllPairs (indexScaleX t) (indexScaleY t) 1 1 :=
  Or.inr ⟨Fin 3,inferInstance,inferInstance,indexParityD,indexParityD_state,indexParity_shared,
    indexScale_forward t⟩

theorem indexScale_all_reverse (_ht : t ∈ Set.Ioo (0:ℝ) 1) :
    indexAllPairs (indexScaleY t) (indexScaleX t) 1 1 :=
  Or.inr ⟨Fin 3,inferInstance,inferInstance,indexParityD,indexParityD_state,indexParity_shared,
    indexScale_reverse t⟩

end QuantumCommon
