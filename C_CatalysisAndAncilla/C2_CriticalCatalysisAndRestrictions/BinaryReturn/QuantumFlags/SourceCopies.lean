import QuantumFlags.WordChannels

/-! Pair the systems at corresponding positions in the two halves of the
input word. Keep every classical flag, in the original order. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped Kronecker

variable {I J O : Type}

private def splitPairs (n : ℕ) (I J : Type) :
    (Fin (n + n) → I × J) ≃ (Fin n → I × I) × (Fin (n + n) → J) :=
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  { toFun := fun x =>
      (fun i => ((x (e (.inl i))).1, (x (e (.inr i))).1), fun i => (x i).2)
    invFun := fun y i =>
      (Sum.elim (fun t => (y.1 t).1) (fun t => (y.1 t).2) (e.symm i), y.2 i)
    left_inv := by
      intro x
      funext i
      obtain ⟨t, rfl⟩ := e.surjective i
      cases t <;> simp
    right_inv := by
      rintro ⟨x,y⟩
      simp }

private theorem split_entry (n : ℕ) (X : Matrix I I ℂ) (A : Matrix J J ℂ)
    (x y : Fin (n + n) → I × J) :
    wordMatrix (n + n) (X ⊗ₖ A) x y =
      (wordMatrix n (X ⊗ₖ X) ⊗ₖ wordMatrix (n + n) A)
        (splitPairs n I J x) (splitPairs n I J y) := by
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  change (∏ t, X (x t).1 (y t).1 * A (x t).2 (y t).2) =
    (∏ t : Fin n, X (x (e (.inl t))).1 (y (e (.inl t))).1 *
      X (x (e (.inr t))).1 (y (e (.inr t))).1) * (∏ t, A (x t).2 (y t).2)
  rw [Finset.prod_mul_distrib, ← e.prod_comp (fun t => X (x t).1 (y t).1),
    Fintype.prod_sum_type, Finset.prod_mul_distrib]

private theorem pair_split [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (n : ℕ) (X Y : Matrix I I ℂ) (A B : Matrix J J ℂ) :
    CommonChannel (wordMatrix (n + n) (X ⊗ₖ A)) (wordMatrix (n + n) (Y ⊗ₖ B))
      (wordMatrix n (X ⊗ₖ X) ⊗ₖ wordMatrix (n + n) A)
      (wordMatrix n (Y ⊗ₖ Y) ⊗ₖ wordMatrix (n + n) B) :=
  channel_reindex (splitPairs n I J) (split_entry n X A) (split_entry n Y B)

theorem joint_label [DecidableEq O] [DecidableEq J] (a : O → ℝ) (b : J → ℝ) :
    labelState a ⊗ₖ labelState b = labelState (jointLaw a b) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [labelState, jointLaw, hi, hj]

/-- Use the same channel on each pair and preserve all the flags. -/
theorem paired_channel [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] (n : ℕ) {X Y : Matrix I I ℂ}
    {a b : O → ℝ} (p q : J → ℝ)
    (h : CommonChannel (X ⊗ₖ X) (Y ⊗ₖ Y) (labelState a) (labelState b)) :
    CommonChannel (wordMatrix (n + n) (X ⊗ₖ labelState p))
      (wordMatrix (n + n) (Y ⊗ₖ labelState q))
      (labelState (jointLaw (wordLaw n a) (wordLaw (n + n) p)))
      (labelState (jointLaw (wordLaw n b) (wordLaw (n + n) q))) := by
  have g := channel_comp (pair_split n X Y (labelState p) (labelState q))
    (channel_keep (channel_power n h) (wordMatrix (n + n) (labelState p))
      (wordMatrix (n + n) (labelState q)))
  simpa only [word_label, joint_label] using g

theorem source_copies
    (h : CommonChannel (rho ⊗ₖ rho) (sigma ⊗ₖ sigma) (labelState P) (labelState Q)) :
    CommonChannel (wordMatrix 28 sourceLeft) (wordMatrix 28 sourceRight)
      (labelState (jointLaw (wordLaw 14 P) (wordLaw 28 (sourceWeight P))))
      (labelState (jointLaw (wordLaw 14 Q) (wordLaw 28 (sourceWeight Q)))) :=
  paired_channel 14 (sourceWeight P) (sourceWeight Q) h

end QuantumFlags
