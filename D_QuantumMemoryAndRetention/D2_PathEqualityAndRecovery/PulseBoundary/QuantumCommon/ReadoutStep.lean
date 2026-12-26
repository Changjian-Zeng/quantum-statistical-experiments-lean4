import QuantumCommon.Core

/-! A rank-one subtraction preserving a downward-closed family of zero entries. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

theorem readout_step {F J : Type} [Fintype F] {R : Matrix F F ℂ} {w : F → ℂ}
    (x : ℕ → F → ℂ) (y : J → F → ℂ) (W : ℕ → J → Prop)
    (hd : ∀ i p j, i ≤ p → W p j → W i j) (i : ℕ) (_hr : R.PosSemidef)
    (hp : ∀ p, p < i → R *ᵥ x p = 0)
    (hz : ∀ p j, W p j → star (x p) ⬝ᵥ (R *ᵥ y j) = 0)
    (hw : ∀ z, star (x i) ⬝ᵥ (R *ᵥ z) = 0 → star w ⬝ᵥ z = 0)
    (he : (R - vecProj w) *ᵥ x i = 0) :
    (∀ p, p < i → star w ⬝ᵥ x p = 0) ∧
    (∀ j, W i j → star w ⬝ᵥ y j = 0) ∧
    (∀ p, p < i+1 → (R - vecProj w) *ᵥ x p = 0) ∧
    (∀ p j, W p j → star (x p) ⬝ᵥ ((R - vecProj w) *ᵥ y j) = 0) := by
  have hv (z : F → ℂ) : vecProj w *ᵥ z = (star w ⬝ᵥ z) • w := by
    rw [vecProj, Matrix.vecMulVec_mulVec]
    ext j
    exact mul_comm _ _
  have hx (p : ℕ) (h : p < i) : star w ⬝ᵥ x p = 0 :=
    hw _ (by rw [hp p h, dotProduct_zero])
  have hy (j : J) (h : W i j) : star w ⬝ᵥ y j = 0 := hw _ (hz i j h)
  refine ⟨hx, hy, ?_, ?_⟩
  · intro p h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
    · rw [Matrix.sub_mulVec, hp p h', hv, hx p h', zero_smul, sub_zero]
    · exact he
  · intro p j h
    rw [Matrix.sub_mulVec, dotProduct_sub, hz p j h, hv]
    rcases lt_or_ge p i with h' | h'
    · have hconj : star (x p) ⬝ᵥ w = 0 := by
        rw [star_dotProduct, hx p h', star_zero]
      rw [dotProduct_smul, hconj, smul_zero, sub_zero]
    · rw [hy j (hd i p j h' h), zero_smul, dotProduct_zero, sub_zero]

end QuantumCommon
