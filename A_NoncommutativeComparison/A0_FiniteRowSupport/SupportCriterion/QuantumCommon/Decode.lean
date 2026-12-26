import QuantumCommon.Core

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι ο : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

/-- A classical label and a k-dimensional quantum register suffice to implement
    only channels with a rank-bounded Kraus representation. -/
theorem merge_branches (k r : ℕ) (V : Fin r → Matrix (Fin k) ι ℂ)
    (D : Fin r → CPTPMap (Fin k) ο) (hs : ∑ t, (V t)ᴴ * V t = 1) :
    ∃ Φ : CPTPMap ι ο, (∀ t, (Φ.kraus t).rank ≤ k) ∧
      ∀ X : Matrix ι ι ℂ, Φ.apply X = ∑ t, (D t).apply (V t * X * (V t)ᴴ) := by
  let F := fun z : Σ t, Fin (D t).krausLen => (D z.1).kraus z.2 * V z.1
  let e := Fintype.equivFin (Σ t, Fin (D t).krausLen)
  have hf : ∑ j, (F (e.symm j))ᴴ * F (e.symm j) = 1 := by
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, F, kraus_gram, hs]
  refine ⟨{ krausLen := Fintype.card (Σ t, Fin (D t).krausLen),
            kraus := fun j => F (e.symm j), trace_preserving := hf }, ?_, ?_⟩
  · intro j
    change (F (e.symm j)).rank ≤ k
    let z := e.symm j
    apply (Matrix.rank_mul_le_left ((D z.1).kraus z.2) (V z.1)).trans
    simpa using Matrix.rank_le_card_width ((D z.1).kraus z.2)
  · intro X
    change ∑ j, F (e.symm j) * X * (F (e.symm j))ᴴ = _
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, F, kraus_outputs]

/-- Multiple encoder Kraus terms may share the same classical outcome.
    The decoder receives only that outcome and the k-dimensional state.
    Refinement to an internal pair of indices leaves its action unchanged. -/
theorem merge_instrument (k r : ℕ) (l : Fin r → ℕ)
    (V : (t : Fin r) → Fin (l t) → Matrix (Fin k) ι ℂ)
    (D : Fin r → CPTPMap (Fin k) ο) (hs : ∑ t, ∑ s, (V t s)ᴴ * V t s = 1) :
    ∃ Φ : CPTPMap ι ο, (∀ t, (Φ.kraus t).rank ≤ k) ∧
      ∀ X : Matrix ι ι ℂ, Φ.apply X = ∑ t, (D t).apply (∑ s, V t s * X * (V t s)ᴴ) := by
  let e := Fintype.equivFin (Σ t, Fin (l t))
  let U := fun z : Σ t, Fin (l t) => V z.1 z.2
  let W := fun j => U (e.symm j)
  let G := fun j => D (e.symm j).1
  have hw : ∑ j, (W j)ᴴ * W j = 1 := by
    rw [← e.sum_comp]
    simp only [W, Equiv.symm_apply_apply, Fintype.sum_sigma]
    exact hs
  obtain ⟨Φ, hΦ, h⟩ := merge_branches k _ W G hw
  refine ⟨Φ, hΦ, fun X => ?_⟩
  rw [h, ← e.sum_comp]
  simp only [W, G, Equiv.symm_apply_apply, Fintype.sum_sigma]
  dsimp [U]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [CPTPMap.apply, CPMap.apply, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]

end QuantumCommon
