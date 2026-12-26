import QuantumCommon.Memory

/-! A joint output condition may constrain all rows at once. Only exact
channel realization is changed here, never the condition on delivered states. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
variable {ι ο χ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Nonempty ο] [Fintype τ]

/-- A register of size k suffices for a prescribed set of acceptable outputs
iff a single joint Gram certificate realizes some member of that same set. -/
theorem accepted_family_iff (X : τ → Matrix ι ι ℂ) (hx : ∀ i, (X i).PosSemidef)
    (k : ℕ) (hk : 1 ≤ k) (accept : (τ → Matrix ο ο ℂ) → Prop) :
    (∃ Y, accept Y ∧ ViaMemory k X Y) ↔ (∃ Y, accept Y ∧ StateGram k X Y) :=
  exists_congr fun Y => and_congr Iff.rfl (memory_gram_iff k hk X Y hx)

/-- Only the delivered system may be approximated. One fixed auxiliary passes
through the same register and is returned in a product state on every row. -/
theorem accepted_return_iff [Fintype χ] [DecidableEq χ] [Nonempty χ]
    (X : τ → Matrix ι ι ℂ) (K : τ → Matrix χ χ ℂ)
    (hx : ∀ i, (X i).PosSemidef) (hc : ∀ i, IsQuantumState (K i))
    (k : ℕ) (hk : 1 ≤ k) (accept : (τ → Matrix ο ο ℂ) → Prop) :
    (∃ Y, accept Y ∧ (∀ i, IsQuantumState (Y i)) ∧
      ViaMemory k (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) ↔
    (∃ Y, accept Y ∧ (∀ i, IsQuantumState (Y i)) ∧
      StateGram k (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) :=
  exists_congr fun _Y => and_congr Iff.rfl (and_congr Iff.rfl
    (memory_gram_iff k hk _ _ (fun i => (hx i).kronecker (hc i).1)))

end QuantumCommon
