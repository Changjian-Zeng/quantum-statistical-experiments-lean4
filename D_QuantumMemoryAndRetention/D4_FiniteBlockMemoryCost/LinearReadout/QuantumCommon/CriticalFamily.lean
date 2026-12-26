import QuantumCommon.DensitySupport
import QuantumCommon.SharpCore

/-! A subspace obstruction is realized by normalized matrices, including
all positive results on proper subexperiments. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {τ ι ο : Type} [Fintype τ] [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

def CriticalFamily (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) : Prop :=
  (∀ i, IsQuantumState (X i)) ∧ (∀ i, IsQuantumState (Y i)) ∧
  ¬ Prepared X Y ∧ ∀ U : Set τ, U ≠ Set.univ →
    Prepared (fun i : ↥U => X i) (fun i : ↥U => Y i)

omit [Fintype τ] [DecidableEq ι] in
theorem crosses_space {X : τ → Matrix ι ι ℂ} {R : τ → Submodule ℂ (ι → ℂ)}
    (he : ∀ i, LinearMap.range (X i).mulVecLin = R i) (S U : Set τ) :
    Crosses X S U ↔ SharpCross R S U := by
  simp only [Crosses, InCommon, SharpCross, he]

theorem realize_critical (R : τ → Submodule ℂ (ι → ℂ)) (T : τ → Submodule ℂ (ο → ℂ))
    (hr : ∀ i, R i ≠ ⊥) (ht : ∀ i, T i ≠ ⊥)
    (hir : ∀ {i j}, R i ≤ R j → i = j)
    (bad : ∃ S U, SharpCross R S U ∧ ¬ SharpCross T S U)
    (small : ∀ {S U}, SharpCross R S U → S ∪ U ≠ Set.univ → SharpCross T S U) :
    ∃ (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ),
      (∀ i, LinearMap.range (X i).mulVecLin = R i) ∧
      (∀ i, LinearMap.range (Y i).mulVecLin = T i) ∧ CriticalFamily X Y := by
  classical
  choose X hx ex using fun i => density_with_support _ (hr i)
  choose Y hy ey using fun i => density_with_support _ (ht i)
  refine ⟨X,Y,ex,ey,hx,hy,?_,?_⟩
  · intro hp
    obtain ⟨S,U,hS,hU⟩ := bad
    have hc := ((prepared_iff_tests hx hy).mp hp).2.2
    exact hU ((crosses_space ey S U).mp (hc _ _ ((crosses_space ex S U).mpr hS)))
  · intro V hV
    apply prepare_of_tests (X := fun i : ↥V => X i) (Y := fun i : ↥V => Y i) (fun i => hx i) (fun i => hy i)
    have he {i j : ↥V} (hl : LinearMap.range (X i).mulVecLin ≤
        LinearMap.range (X j).mulVecLin) : i = j :=
      Subtype.ext (hir (by rw [← ex, ← ex]; exact hl))
    refine ⟨?_,?_,?_⟩
    · intro i j e
      change X i = X j at e
      exact congrArg (fun k : ↥V => Y k) (he (by rw [e]))
    · intro i j h
      rw [he h]
    · intro S U hc
      apply (crosses_image Y (fun i : ↥V => i.val) S U).mpr
      apply (crosses_space ey _ _).mpr
      apply small ((crosses_space ex _ _).mp ((crosses_image X (fun i : ↥V => i.val) S U).mp hc))
      intro hall
      apply hV
      apply Set.eq_univ_of_forall
      intro i
      have hi := hall.symm.subset (Set.mem_univ i)
      rcases hi with (⟨j,_,rfl⟩ | ⟨j,_,rfl⟩) <;> exact j.property

theorem critical_size {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    (h : CriticalFamily X Y) (k : ℕ)
    (hu : (∀ U : Set τ, U.ncard ≤ k →
      Prepared (fun i : ↥U => X i) (fun i : ↥U => Y i)) → Prepared X Y) :
    Fintype.card τ ≤ k := by
  by_contra! hlt
  apply h.2.2.1
  apply hu
  intro U hU
  apply h.2.2.2 U
  rintro rfl
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at hU
  exact hlt.not_ge hU

end QuantumCommon
