import QuantumCommon.TailDemand
import QuantumCommon.FullFiber

namespace QuantumCommon
open QuantumCat

def delayedMultiples (g D : ℕ) : AddSubmonoid ℕ where
  carrier := {n | g ∣ n ∧ (n = 0 ∨ g*D ≤ n)}
  zero_mem' := ⟨dvd_zero _, Or.inl rfl⟩
  add_mem' := by
    rintro n m ⟨hd,hn⟩ ⟨he,hm⟩
    exact ⟨dvd_add hd he,by omega⟩

theorem delayed_period (g D : ℕ) (hg : 0 < g) :
    LengthPeriod (delayedMultiples g D) g (g*D) :=
  ⟨hg,fun _ hn => hn.1,fun _ hn hd => ⟨hd,.inr hn⟩⟩

theorem delayed_cost (g D : ℕ) (hg : 0 < g) (hD : 0 < D) :
    minCatDim (delayedMultiples g D) 1 = g*D := by
  have hs := (delayed_period g D hg).nontrivial
  apply le_antisymm
  · apply minCatDim_le_of_mul_mem (Nat.mul_pos hg hD)
    rw [mul_one]
    exact ⟨dvd_mul_right _ _, .inr le_rfl⟩
  · have hm := minCatDim_mul_mem hs 1
    rw [mul_one] at hm
    exact hm.2.resolve_left (minCatDim_pos hs 1).ne'

/-- The cost of retaining a finite prefix can be an arbitrary integer
factor even with rational faithful irreducible binary experiments. -/
theorem prefix_overhead (g D : ℕ) (hg : 0 < g) (hD : 0 < D) :
    ∃ d, ∃ X Y : Experiment 2 d, Realizes (delayedMultiples g D) X Y ∧
      ∀ b : ℕ,
      ((∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
        ∀ n m, fixedBlocks X Y K n m ↔ m ≤ n) ↔ g*D ≤ b) ∧
      ((∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
        ServesTail (fun _ => True) (fixedBlocks X Y K)) ↔ g ≤ b) := by
  have p := delayed_period g D hg
  obtain ⟨d,X,Y,r⟩ := realize_lengths _ p.nontrivial
  exact ⟨d,X,Y,r,fun b => ⟨by
    rw [← delayed_cost g D hg hD]
    exact (r.full_bound b).1, (r.tail_minimum p b).1⟩⟩

end QuantumCommon
