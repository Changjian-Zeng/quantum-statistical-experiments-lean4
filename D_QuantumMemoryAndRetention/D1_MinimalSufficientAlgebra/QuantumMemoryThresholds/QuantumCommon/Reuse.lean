import QuantumCommon.Operational

/-! Concatenate two blocks with the *same* catalyst, never its tensor square.
The intermediate output is exactly a product, so the second channel may use
the returned register while leaving the first output untouched. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker
variable {ι ο α β κ τ : Type} [Fintype ι] [Fintype ο] [Fintype α] [Fintype β]
  [Fintype κ] [DecidableEq ι] [DecidableEq ο] [DecidableEq α] [DecidableEq β]
  [DecidableEq κ]

theorem exact_id (X : τ → Matrix ι ι ℂ) : Exact X X :=
  ⟨CPTPMap.id ι, fun i => by simp⟩

private def swapTail (ι α κ : Type) : ((ι × α) × κ) ≃ ((ι × κ) × α) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq ι] [DecidableEq α] [DecidableEq κ] in
private theorem swap_eq (A : Matrix ι ι ℂ) (B : Matrix α α ℂ) (C : Matrix κ κ ℂ) :
    ((A ⊗ₖ C) ⊗ₖ B).submatrix (swapTail ι α κ) (swapTail ι α κ) = (A ⊗ₖ B) ⊗ₖ C := by
  ext x y
  simp only [submatrix_apply,kroneckerMap_apply,swapTail,Equiv.coe_fn_mk]
  ring

omit [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq ι] [DecidableEq α] [DecidableEq κ] in
private theorem assoc_eq (A : Matrix ι ι ℂ) (B : Matrix α α ℂ) (C : Matrix κ κ ℂ) :
    (A ⊗ₖ (B ⊗ₖ C)).submatrix (Equiv.prodAssoc ι α κ) (Equiv.prodAssoc ι α κ) =
      (A ⊗ₖ B) ⊗ₖ C := by
  ext x y
  simp [kroneckerMap_apply,mul_assoc]

theorem exact_reuse {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    {Z : τ → Matrix α α ℂ} {W : τ → Matrix β β ℂ} {K : τ → Matrix κ κ ℂ}
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i))
    (g : Exact (fun i => Z i ⊗ₖ K i) (fun i => W i ⊗ₖ K i)) :
    Exact (fun i => (X i ⊗ₖ Z i) ⊗ₖ K i) (fun i => (Y i ⊗ₖ W i) ⊗ₖ K i) := by
  obtain ⟨Φ,hΦ⟩ := exact_kron h (exact_id Z)
  obtain ⟨Ψ,hΨ⟩ := exact_kron (exact_id Y) g
  apply exact_trans (Y := fun i => (Y i ⊗ₖ Z i) ⊗ₖ K i)
  · refine ⟨relabel (swapTail ι α κ) (swapTail ο α κ) Φ, fun i => ?_⟩
    dsimp only at hΦ ⊢
    rw [← swap_eq, relabel_apply, hΦ i, swap_eq]
  · refine ⟨relabel (Equiv.prodAssoc ο α κ) (Equiv.prodAssoc ο β κ) Ψ, fun i => ?_⟩
    dsimp only at hΨ ⊢
    rw [← assoc_eq, relabel_apply, hΨ i, assoc_eq]

variable (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) (K : τ → Matrix κ κ ℂ)

def fixedBlocks (n m : ℕ) : Prop :=
  Exact (fun i => tensorPowerMat (X i) n ⊗ₖ K i) (fun i => tensorPowerMat (Y i) m ⊗ₖ K i)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem split_kept (A : Matrix ι ι ℂ) (C : Matrix κ κ ℂ) (n k : ℕ) :
    tensorPowerMat A (n+k) ⊗ₖ C =
      ((tensorPowerMat A n ⊗ₖ tensorPowerMat A k) ⊗ₖ C).submatrix
        ((splitWord ι n k).prodCongr (Equiv.refl κ))
        ((splitWord ι n k).prodCongr (Equiv.refl κ)) := by
  rw [tensor_split]
  rfl

theorem fixed_stable (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1) :
    BlockStable (fixedBlocks X Y K) := by
  constructor
  · intro n
    exact exact_kron (exact_empty X Y hx n) (exact_id K)
  · intro n m k l h g
    obtain ⟨Φ,hΦ⟩ := exact_reuse h g
    refine ⟨relabel ((splitWord ι n k).prodCongr (Equiv.refl κ))
      ((splitWord ο m l).prodCongr (Equiv.refl κ)) Φ, fun i => ?_⟩
    dsimp only at hΦ ⊢
    rw [split_kept, split_kept (Y i), relabel_apply, hΦ i]
  · intro n m k h le
    exact exact_trans h (exact_kron (discard_power Y hy le) (exact_id K))

end QuantumCommon
