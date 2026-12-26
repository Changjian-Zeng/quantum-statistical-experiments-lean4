import QuantumCommon.IndexCovered
import QuantumCommon.IndexOrderSumFixed

/-! A support requirement indexed by a family of subsets. Every prescribed
subset must have a common positive auxiliary lower bound of its own. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 700000

variable {τ E I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ} {R : E → Set τ}

def indexAcross (R : E → Set τ) (X : τ → Sq I) (Y : τ → Sq J) (n m : ℕ) : Prop :=
  plainBlocks X Y n m ∨
    ∃ (K : Type) (_f : Fintype K) (_d : DecidableEq K) (D : τ → Sq K),
      (∀ i, IsQuantumState (D i)) ∧
      (∀ e, IndexCommon (fun i : R e => D i.val)) ∧ fixedBlocks X Y D n m

theorem indexAcross_restrict (h : indexAcross R X Y n m) (e : E) :
    indexCovered (fun i : R e => X i.val) (fun i : R e => Y i.val) n m := by
  rcases h with ⟨T,hT⟩ | ⟨K,f,d,D,hd,hc,T,hT⟩
  · exact Or.inl ⟨T,fun i => hT i.val⟩
  · exact Or.inr ⟨K,f,d,fun i => D i.val,fun i => hd i.val,hc e,T,fun i => hT i.val⟩

private theorem indexOrder_add_aux (h : indexCovered X Y n m) :
    ∃ (K : Type) (_f : Fintype K) (_d : DecidableEq K) (D : τ → Sq K),
      (∀ i, IsQuantumState (D i)) ∧ IndexCommon D ∧ fixedBlocks X Y D n m := by
  rcases h with h | h
  · let P := (1 : Sq (Fin 1))
    have hp : IsQuantumState P := ⟨PosSemidef.one,by simp [P]⟩
    refine ⟨Fin 1,inferInstance,inferInstance,fun _ => P,fun _ => hp,?_,
      exact_kron h (exact_id (fun _ => P))⟩
    exact ⟨P,hp.1,by rw [hp.2,Complex.one_re]; exact zero_lt_one,
      fun _ => by rw [sub_self]; exact PosSemidef.zero⟩
  · exact h

/-- Off the given subset the auxiliary contributes zero and the local channel
has no prescribed action on any normalized input for that label. -/
theorem indexOrder_local (S : Set τ)
    (h : indexCovered (fun i : S => X i.val) (fun i : S => Y i.val) n m) :
    ∃ (K : Type) (_f : Fintype K) (_d : DecidableEq K) (D : τ → Sq K),
      (∀ i, (D i).PosSemidef) ∧ (∀ i, (D i).trace.re ≤ 1) ∧
      (∀ i ∈ S, (D i).trace.re = 1) ∧ IndexCommon (fun i : S => D i.val) ∧
      fixedBlocks X Y D n m := by
  classical
  obtain ⟨K,f,d,L,hl,hc,T,hT⟩ := indexOrder_add_aux h
  let D := fun i => if hi : i ∈ S then L ⟨i,hi⟩ else 0
  have he (i : S) : D i.val = L i := dite_eq_left i.property
  refine ⟨K,f,d,D,?_,?_,?_,?_,T,?_⟩
  · intro i
    unfold D
    split
    · exact (hl _).1
    · exact PosSemidef.zero
  · intro i
    by_cases hi : i ∈ S
    · rw [he ⟨i,hi⟩,(hl _).2,Complex.one_re]
    · simp [D,hi]
  · intro i hi
    rw [he ⟨i,hi⟩,(hl _).2,Complex.one_re]
  · rwa [show (fun i : S => D i.val) = L from funext he]
  · intro i
    change T.apply (tensorPowerMat (X i) n ⊗ₖ D i) = tensorPowerMat (Y i) m ⊗ₖ D i
    by_cases hi : i ∈ S
    · rw [he ⟨i,hi⟩]
      exact hT ⟨i,hi⟩
    · simp [D,hi]
      exact map_zero T.toLinearMap

end QuantumCommon
