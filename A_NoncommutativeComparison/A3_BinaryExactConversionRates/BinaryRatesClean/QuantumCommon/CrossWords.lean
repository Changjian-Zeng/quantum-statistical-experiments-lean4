import BlockDiagMemory.Basic

/-! Tensor powers of ternary erasure outputs as probability measures on words. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

/-- The mass of one word under the product law. -/
def cross_wordProb (x : Fin 3 → ℝ) (m : ℕ) (w : Fin m → Fin 3) : ℝ := ∏ i, x (w i)

/-- Diagonal states tensor to the actual product law, with all coherences zero. -/
theorem cross_word_diag (x : Fin 3 → ℝ) (m : ℕ) :
    tensorPowerMat (diagonal (fun i => (x i : ℂ))) m =
      diagonal (fun w => (cross_wordProb x m w : ℂ)) := by
  ext u v
  rw [tensorPowerMat_apply]
  by_cases huv : u = v
  · subst v
    simp [cross_wordProb]
  · rw [diagonal_apply_ne _ huv]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem cross_word_sum (x : Fin 3 → ℝ) (m : ℕ) (hx : ∑ j, x j = 1) :
    ∑ w, cross_wordProb x m w = 1 := by
  have he := Fintype.prod_sum (fun (_ : Fin m) (j : Fin 3) => x j)
  simpa only [cross_wordProb, hx, Finset.prod_const_one] using he.symm

/-- Away from the all-erased word, at least one input gives zero mass.
The statement includes the empty word and vanishing erasure probabilities. -/
theorem cross_word_data (p q : ℝ) (m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let x := cross_wordProb ![p,1-p,0] m
    let y := cross_wordProb ![q,0,1-q] m
    let d : Fin m → Fin 3 := fun _ => 0
    (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ (∑ i, x i = 1) ∧ (∑ i, y i = 1) ∧
      (∀ i, i ≠ d → x i = 0 ∨ y i = 0) ∧ x d = p^m ∧ y d = q^m := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply Finset.prod_nonneg
    intro j _
    generalize i j = k
    fin_cases k <;> simp [hp, sub_nonneg.mpr hp']
  · intro i
    apply Finset.prod_nonneg
    intro j _
    generalize i j = k
    fin_cases k <;> simp [hq, sub_nonneg.mpr hq']
  · apply cross_word_sum
    simp [Fin.sum_univ_succ]
  · apply cross_word_sum
    simp [Fin.sum_univ_succ]
  · intro i hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    change i j ≠ 0 at hj
    have h : i j = 1 ∨ i j = 2 := by omega
    rcases h with h | h
    · right
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h])
    · left
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h])
  · simp [cross_wordProb]
  · simp [cross_wordProb]

end QuantumCommon
