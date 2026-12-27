import NcPathCost
import NxRebase

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}

omit [Fintype U] [Fintype Q] [Fintype I] [DecidableEq U] in
theorem frame_in (m : ℕ) (U Q I : Type) [DecidableEq U] [DecidableEq Q] [DecidableEq I] :
    FrameMat m I (BMat (Sum.inl : U → U ⊕ Q)) =
      BMat (manyIn Q : Space m U I → Space m (U ⊕ Q) I) := by
  ext x y
  simp only [of_apply,Matrix.one_apply]
  by_cases hx : x = manyIn Q y
  · subst x
    simp [manyIn]
  rw [ite_eq_right hx]
  by_cases hr : x.2 = y.2
  · have hn : ∃ i, x.1 i ≠ Sum.inl (y.1 i) := by
      by_contra! h
      exact hx (Prod.ext (funext h) hr)
    obtain ⟨i,hi⟩ := hn
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi),mul_zero]
  rw [ite_eq_right hr,zero_mul]

theorem path_action_corner (F : Super m (U ⊕ Q) I O) (A : Sq (Space m U I)) :
    let B := BMat (manyIn Q : Space m U O → Space m (U ⊕ Q) O)
    ActionMap (ExtendSlots (RebaseSlot (BMat (Sum.inl : U → U ⊕ Q))) F) A =
      Bᴴ * ActionMap F (ManyInset Q A) * B := by
  rw [frame_rebase,frame_in,frame_in]

omit [Fintype R] [DecidableEq R] in
theorem path_action_mul (A : Super m D O R) (B : Super m D I O) :
    ActionMap (A * B) = (ActionMap A).comp (ActionMap B) := by
  apply super_injective m D I R
  rw [super_comp,action_grid,action_grid,action_grid]

end NoncommutingTargetRates
