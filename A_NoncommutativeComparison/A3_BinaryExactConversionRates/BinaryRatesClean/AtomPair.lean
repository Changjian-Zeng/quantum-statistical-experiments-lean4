import LayerAtom

noncomputable section
namespace NearForms
open Matrix
open scoped ComplexOrder MatrixOrder

set_option maxHeartbeats 650000

variable {D : Type} [Fintype D] [DecidableEq D]

theorem atom_expand (f : Matrix D D ℂ →ₗ[ℂ] ℂ) (A : Matrix D D ℂ) :
    f A = ∑ i, ∑ j, A i j * f (Matrix.single i j 1) := by
  have e : (∑ i, ∑ j, A i j • Matrix.single i j (1 : ℂ)) = A := by
    ext i j : 1
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg f e.symm

theorem atom_pair (f : Matrix D D ℂ →ₗ[ℂ] ℂ) (hf : f 1 ≠ 0)
    (h : ∀ i j k l, f (Matrix.single i j 1) * f (Matrix.single k l 1) =
      f (Matrix.single i l 1) * f (Matrix.single k j 1)) :
    ∃ u v : D → ℂ, star u ⬝ᵥ v = f 1 ∧ ∀ A, f A = star u ⬝ᵥ (A *ᵥ v) := by
  have nz : ∃ k l, f (Matrix.single k l 1) ≠ 0 := by
    by_contra! none
    apply hf
    rw [atom_expand]
    simp [none]
  obtain ⟨k, l, hk⟩ := nz
  let u (i : D) := star (f (Matrix.single i l 1))
  let v (j : D) := f (Matrix.single k j 1) / f (Matrix.single k l 1)
  have entry (i j : D) : f (Matrix.single i j 1) = star (u i) * v j := by
    unfold u v
    rw [star_star, ← mul_div_assoc, eq_div_iff hk]
    exact h i j k l
  have repr (A : Matrix D D ℂ) : f A = star u ⬝ᵥ (A *ᵥ v) := by
    rw [atom_expand, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [entry, mul_left_comm]
  exact ⟨u, v, by simpa only [Matrix.one_mulVec] using (repr 1).symm, repr⟩

end NearForms

#print axioms NearForms.atom_expand
#print axioms NearForms.atom_pair
