import QuantumFlags.DiscardWords

/-! Parallel repetition and discarding for exact two-state conversions.
The length bound is sufficient and does not assert optimality. -/
noncomputable section
namespace QuantumFlags
open Matrix

variable {I O : Type}

private def chunkWord (n k : ℕ) (I : Type) :
    (Fin (n * k) → I) ≃ (Fin k → Fin n → I) :=
  let e : Fin n × Fin k ≃ Fin (n * k) := finProdFinEquiv
  { toFun := fun x j i => x (e (i,j))
    invFun := fun y t => y (e.symm t).2 (e.symm t).1
    left_inv := by
      intro x
      funext t
      simp
    right_inv := by
      intro y
      funext j i
      simp }

private theorem chunk_entry (n k : ℕ) (X : Matrix I I ℂ) (x y : Fin (n * k) → I) :
    wordMatrix (n * k) X x y =
      wordMatrix k (wordMatrix n X) (chunkWord n k I x) (chunkWord n k I y) := by
  let e : Fin n × Fin k ≃ Fin (n * k) := finProdFinEquiv
  change (∏ t, X (x t) (y t)) = _
  rw [← e.prod_comp (fun t => X (x t) (y t)), Fintype.prod_prod_type, Finset.prod_comm]
  rfl

private theorem unchunk_entry (n k : ℕ) (X : Matrix I I ℂ) (x y : Fin k → Fin n → I) :
    wordMatrix k (wordMatrix n X) x y =
      wordMatrix (n * k) X ((chunkWord n k I).symm x) ((chunkWord n k I).symm y) := by
  rw [chunk_entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable [Fintype I] [DecidableEq I] [Fintype O]

def Copies (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (n m : ℕ) : Prop :=
  CommonChannel (wordMatrix n X) (wordMatrix n Y) (wordMatrix m U) (wordMatrix m V)

variable [DecidableEq O] {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

/-- Repetition uses the same channel for every block and both states. -/
theorem copies_repeat {n m : ℕ} (h : Copies X Y U V n m) (k : ℕ) :
    Copies X Y U V (n * k) (m * k) :=
  channel_comp (channel_reindex (chunkWord n k I) (chunk_entry n k X) (chunk_entry n k Y))
    (channel_comp (channel_power k h)
      (channel_reindex (chunkWord m k O).symm (unchunk_entry m k U) (unchunk_entry m k V)))

/-- Keep as many whole blocks as fit and discard any excess output. -/
theorem block_yield (tx : X.trace = 1) (ty : Y.trace = 1)
    (tu : U.trace = 1) (tv : V.trace = 1)
    (h : Copies X Y U V 28 29) (n m : ℕ) (le : m ≤ 29 * (n / 28)) :
    Copies X Y U V n m := by
  have hn : 28 * (n / 28) ≤ n := by omega
  exact channel_comp (drop_suffix tx ty n _ hn)
    (channel_comp (copies_repeat h (n / 28)) (drop_suffix tu tv _ m le))

theorem block_equal (tx : X.trace = 1) (ty : Y.trace = 1)
    (tu : U.trace = 1) (tv : V.trace = 1)
    (h : Copies X Y U V 28 29) (n : ℕ) (hn : 756 ≤ n) :
    Copies X Y U V n n :=
  block_yield tx ty tu tv h n n (by omega)

end QuantumFlags
