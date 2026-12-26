import QuantumCommon.LoopData

/-! An unnormalized common eigenbasis of the two simultaneous flips
and the two simultaneous signs. Every vector has squared norm two. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

def loopBellSeed (b z : Fin 2 × Fin 2) : ℂ :=
  if (b.1 = 0 ↔ z.1 = z.2) then
    if b.2 = 0 ∨ z.1 = 0 then 1 else -1
  else 0

theorem loop_bell_seed_orthogonal (b c : Fin 2 × Fin 2) (h : b ≠ c) :
    star (loopBellSeed b) ⬝ᵥ loopBellSeed c = 0 := by
  obtain ⟨i,j⟩ := b
  obtain ⟨k,l⟩ := c
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | exact (h rfl).elim |
      norm_num [loopBellSeed,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem loop_bell_seed_resolution :
    (∑ b, vecProj (loopBellSeed b)) =
      (2:ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.sum_apply,loopBellSeed,vecProj_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two,Matrix.one_apply]

private theorem loop_bell_flip (b : Fin 2 × Fin 2) :
    (loopFlip ⊗ₖ loopFlip) *ᵥ loopBellSeed b =
      (if b.2 = 0 then (1 : ℂ) else -1) • loopBellSeed b := by
  obtain ⟨i,j⟩ := b
  funext ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [loopFlip,loopBellSeed,mulVec,dotProduct,kroneckerMap_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

private theorem loop_bell_sign (b : Fin 2 × Fin 2) :
    (loopSign ⊗ₖ loopSign) *ᵥ loopBellSeed b =
      (if b.1 = 0 then (1 : ℂ) else -1) • loopBellSeed b := by
  obtain ⟨i,j⟩ := b
  funext ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [loopSign,loopBellSeed,mulVec,dotProduct,kroneckerMap_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

theorem loop_bell_eigen (b : Fin 2 × Fin 2) (i j : Fin 4) :
    ∃ c : ℂ, (loopU i j ⊗ₖ loopU i j) *ᵥ loopBellSeed b = c • loopBellSeed b := by
  unfold loopU
  split
  · exact ⟨_,loop_bell_flip b⟩
  · split
    · exact ⟨_,loop_bell_sign b⟩
    · exact ⟨1,by rw [one_kronecker_one,one_mulVec,one_smul]⟩

end QuantumCommon
