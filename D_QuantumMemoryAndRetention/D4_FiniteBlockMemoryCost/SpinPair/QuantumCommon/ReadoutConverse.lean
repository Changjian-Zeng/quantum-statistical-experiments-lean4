import QuantumCommon.Core

/-! Orthogonality of the residual sum on a downward closed family. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {F J : Type} [Fintype F]

theorem readout_converse (x : ℕ → F → ℂ) (y : J → F → ℂ) (W : ℕ → J → Prop)
    (hd : ∀ i p j, i ≤ p → W p j → W i j) (d : ℕ) (w : ℕ → F → ℂ)
    (hx : ∀ i, i < d → ∀ p, p < i → star (w i) ⬝ᵥ x p = 0)
    (hy : ∀ i, i < d → ∀ j, W i j → star (w i) ⬝ᵥ y j = 0) :
    ∀ p j, W p j →
      star (x p) ⬝ᵥ ((∑ i ∈ Finset.range d, vecProj (w i)) *ᵥ y j) = 0 := by
  intro p j hp
  rw [Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [vecProj, Matrix.vecMulVec_mulVec, dotProduct_smul]
  rcases le_or_gt i p with hle | hgt
  · simp [hy i h j (hd i p j hle hp)]
  · rw [star_dotProduct (x p) (w i), hx i h p hgt, star_zero, smul_zero]

theorem readout_zero_of_cover [DecidableEq F] (x : ℕ → F → ℂ) (d : ℕ)
    (h : ∀ j : F, ∃ p, p < d ∧ x p = Pi.single j 1) (T : Matrix F F ℂ)
    (ht : ∀ p, p < d → T *ᵥ x p = 0) : T = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨p,hp,he⟩ := h j
  rw [← he, ht p hp, Matrix.zero_mulVec]

theorem readout_zero_of_frame [DecidableEq F] (x : ℕ → F → ℂ) (d : ℕ)
    (h : ∑ p ∈ Finset.range d, vecProj (x p) = 1) (T : Matrix F F ℂ)
    (ht : ∀ p, p < d → T *ᵥ x p = 0) : T = 0 := by
  rw [← Matrix.mul_one T, ← h, Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro p hp
  rw [vecProj, Matrix.mul_vecMulVec, ht p (Finset.mem_range.mp hp)]
  ext i j
  simp [Matrix.vecMulVec_apply]

end QuantumCommon
