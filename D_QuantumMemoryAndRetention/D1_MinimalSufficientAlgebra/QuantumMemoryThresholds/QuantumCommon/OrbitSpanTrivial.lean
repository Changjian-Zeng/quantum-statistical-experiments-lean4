import QuantumCommon.OrbitSpanCat

/-! A one-dimensional auxiliary experiment preserves the same branch bound. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped Kronecker

def trivialOrb : QuantumCat.Experiment 2 1 := fun _ => 1

theorem trivialOrb_nonorthogonal : QuantumCat.IsPairwiseNonOrthogonal trivialOrb := by
  refine ⟨Nat.zero_lt_one, fun _ => ⟨QuantumCat.isPSD_one _, ?_⟩, ?_⟩
  · simp [trivialOrb]
  · intro i j
    simp [trivialOrb]

theorem rankExact_trivialOrb {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {X : Fin 2 → Matrix ι ι ℂ} (h : RankExact k X X) :
    RankExact k (fun i => X i ⊗ₖ trivialOrb i) (fun i => X i ⊗ₖ trivialOrb i) := by
  let e : ι ≃ ι × Fin 1 :=
    { toFun := fun i => (i,0)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _) }
  have he : (fun i => X i ⊗ₖ trivialOrb i) = fun i => reindex e e (X i) := by
    funext i
    ext ⟨a,b⟩ ⟨c,d⟩
    have hbd : b = d := Subsingleton.elim _ _
    subst d
    simp [trivialOrb, reindex_apply, e]
  rw [he]
  exact (rankExact_reindex e X).mp h

end QuantumCommon
