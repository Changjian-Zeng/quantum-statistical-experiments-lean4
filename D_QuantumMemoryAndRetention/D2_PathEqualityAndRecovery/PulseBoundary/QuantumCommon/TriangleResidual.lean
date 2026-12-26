import QuantumCommon.TriangleWeak
import QuantumCommon.ReadoutResidual

/-! A triangular vector decomposition indexed by the given finite order. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F] {d : ℕ}

theorem triangle_frame {J : Type} (x : Fin d → F → ℂ) (y : J → F → ℂ)
    (W : Fin d → J → Prop) {R : Matrix F F ℂ}
    (hd : ∀ i p j, i ≤ p → W p j → W i j)
    (hf : ∑ i, vecProj (x i) = 1) (hr : R.PosSemidef)
    (hz : ∀ p j, W p j → star (x p) ⬝ᵥ (R *ᵥ y j) = 0) :
    ∃ w : Fin d → F → ℂ,
      (∀ i p, p < i → star (w i) ⬝ᵥ x p = 0) ∧
      (∀ i j, W i j → star (w i) ⬝ᵥ y j = 0) ∧ R = ∑ i, vecProj (w i) := by
  let X := fun p : ℕ => if hp : p < d then x ⟨p,hp⟩ else 0
  let S := fun (p : ℕ) (j : J) => ∃ hp : p < d, W ⟨p,hp⟩ j
  have hX (p : Fin d) : X p.val = x p := dite_eq_left p.isLt
  have hS (i p : ℕ) (j : J) (h : i ≤ p) (hp : S p j) : S i j := by
    obtain ⟨hp,hj⟩ := hp
    exact ⟨lt_of_le_of_lt h hp,hd _ _ j h hj⟩
  have hF : ∑ p ∈ Finset.range d, vecProj (X p) = 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [hX] using hf
  have hZ (p : ℕ) (j : J) (h : S p j) : star (X p) ⬝ᵥ (R *ᵥ y j) = 0 := by
    obtain ⟨hp,hj⟩ := h
    rw [show X p = x ⟨p,hp⟩ from dite_eq_left hp]
    exact hz _ j hj
  obtain ⟨w,h1,h2,h3⟩ := readout_frame X y S hS d hF hr hZ
  refine ⟨fun i => w i.val, ?_, fun i j h => h2 i.val i.isLt j ⟨i.isLt,h⟩, ?_⟩
  · intro i p hp
    rw [← hX p]
    exact h1 i.val i.isLt p.val hp
  · rw [← Fin.sum_univ_eq_sum_range] at h3
    exact h3

/-- Once positivity of the residual is known, each remaining column
annihilates all preceding left directions and all assigned right directions. -/
theorem triangle_residual (x y a b : Fin d → F → ℂ)
    (W : Fin d → Fin d → Prop) [DecidableRel W]
    (δ : Fin d → Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℂ)
    (hd : ∀ i j p q, i ≤ p → j ≤ q → W p q → W i j)
    (hx : ∀ p i, p < i → star (x p) ⬝ᵥ a i = 0)
    (hy : ∀ q j, q < j → star (y q) ⬝ᵥ b j = 0)
    (ha : ∀ i j, W i j → star (a i) ⬝ᵥ y j = 0)
    (hb : ∀ i j, W i j → star (x i) ⬝ᵥ b j = 0)
    (hD : (Matrix.of a)ᵀ * D * ((Matrix.of b)ᵀ)ᴴ = 1)
    (hf : ∑ i, vecProj (x i) = 1)
    (hr : (1 - ∑ i, ∑ j, if W i j then pairEffect (a i) (b j) (δ i j) (D i j)
      else 0).PosSemidef) :
    ∃ w : Fin d → F → ℂ,
      (∀ i p, p < i → star (w i) ⬝ᵥ x p = 0) ∧
      (∀ i j, W i j → star (w i) ⬝ᵥ y j = 0) ∧
      1 - (∑ i, ∑ j, if W i j then pairEffect (a i) (b j) (δ i j) (D i j)
        else 0) = ∑ i, vecProj (w i) := by
  exact triangle_frame x y W (fun i p j h => hd i j p j h le_rfl) hf hr
    (fun _ _ hpq => triangle_cancel x y a b W δ D hd hx hy ha hb hD hpq)

end QuantumCommon
