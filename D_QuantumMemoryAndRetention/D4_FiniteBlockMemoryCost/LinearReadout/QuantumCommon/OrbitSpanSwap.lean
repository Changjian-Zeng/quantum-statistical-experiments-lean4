import QuantumCommon.OrbitSpanSym
import QuantumCommon.OrbitFreqWedge

/-! Annihilation by every permuted alternating contraction forces symmetry. -/
namespace QuantumCommon
open Matrix
variable {n : ℕ} {x : (Fin (n+2) → Fin 2) → ℂ}

private theorem send_pair {i j : Fin (n+2)} (h : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (n+2)), σ i = 0 ∧ σ j = 1 := by
  let e := Equiv.swap i 0
  have hi : e i = 0 := Equiv.swap_apply_left _ _
  have hj : 0 ≠ e j := fun hh => h (e.injective (hi.trans hh))
  refine ⟨Equiv.swap (e j) 1 * e, ?_, Equiv.swap_apply_left _ _⟩
  rw [Equiv.Perm.mul_apply, hi, Equiv.swap_apply_of_ne_of_ne hj zero_ne_one]

private theorem invariant_swap
    (h : ∀ σ : Equiv.Perm (Fin (n+2)), (orbitWedge n)ᴴ *ᵥ (orbitPerm σ *ᵥ x) = 0)
    {i j : Fin (n+2)} (hij : i ≠ j) (w : Fin (n+2) → Fin 2) :
    x (w ∘ Equiv.swap i j) = x w := by
  obtain ⟨σ, hi, hj⟩ := send_pair hij
  have hc (k : Fin (n+2)) : Equiv.swap 0 1 (σ k) = σ (Equiv.swap i j k) := by
    rw [← hi, ← hj]
    simp only [Equiv.swap_apply_def, σ.injective.eq_iff, apply_ite σ]
  have hh := orbit_wedge_swap (h σ) (w ∘ σ.symm)
  rw [orbitPerm_mulVec, orbitPerm_mulVec] at hh
  have hl : ((w ∘ σ.symm) ∘ Equiv.swap 0 1) ∘ σ = w ∘ Equiv.swap i j := by
    funext k
    simp only [Function.comp_apply, hc, Equiv.symm_apply_apply]
  have hr : (w ∘ σ.symm) ∘ σ = w := by
    funext k
    simp
  rwa [hl,hr] at hh

/-- Every pair of positions can be brought to the two leading positions. -/
theorem orbit_wedge_invariant
    (h : ∀ σ : Equiv.Perm (Fin (n+2)), (orbitWedge n)ᴴ *ᵥ (orbitPerm σ *ᵥ x) = 0)
    (σ : Equiv.Perm (Fin (n+2))) (w : Fin (n+2) → Fin 2) :
    x (w ∘ σ) = x w := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap τ i j hij ih => exact (invariant_swap h hij (w ∘ τ)).trans ih

/-- The symmetric summand and the permuted alternating contractions
jointly detect every nonzero vector. -/
theorem orbit_wedge_detect (hx : x ≠ 0) (h : orbitSym (n+2) *ᵥ x = 0) :
    ∃ σ : Equiv.Perm (Fin (n+2)), (orbitWedge n)ᴴ *ᵥ (orbitPerm σ *ᵥ x) ≠ 0 := by
  by_contra! hn
  exact orbitSym_ne_zero hx (orbit_wedge_invariant hn) h

end QuantumCommon
