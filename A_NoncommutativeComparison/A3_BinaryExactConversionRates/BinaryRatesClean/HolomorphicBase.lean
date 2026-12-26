import BiSupport
import WordGrades

noncomputable section
namespace SphereCalculus
open MvPolynomial SphereMoments CongruentForms CircleLimits RayForms Matrix

theorem holo_mono {D : Type} [Fintype D] [DecidableEq D] (x : D → ℂ)
    {m : ℕ} {s : D ⊕ D →₀ ℕ} (c : ℂ)
    (a : (∑ i, s (Sum.inl i)) = 0 + m) (b : (∑ i, s (Sum.inr i)) = 0) :
    field (monomial s c) ∈ wordGrades x m 0 := by
  rw [zero_add] at a
  have zero (i : D) : s (Sum.inr i) = 0 := by
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum
      (f := fun j => s (Sum.inr j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq b)
  obtain ⟨w, hw⟩ := power_word (fun i => s (Sum.inl i)) a
  let t : ↥(typeSet D m) := ⟨fun i => s (Sum.inl i),
    Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩⟩
  let d := (Real.sqrt (multiplicity m t.val) : ℂ)
  have ne : d ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiplicity_pos t.property))).ne'
  let v : ↥(typeSet D m) → ℂ := Pi.single t (star (c / d))
  rw [wordGrades]
  refine Submodule.subset_span ⟨symColumn D m *ᵥ v, ⟨v, rfl⟩, ?_⟩
  apply ContinuousMap.ext
  intro z
  change ev z (monomial s c) = star (symColumn D m *ᵥ v) ⬝ᵥ wordVector z m
  rw [mono_ev, sym_dot, powerPair, dotProduct, Finset.sum_eq_single t]
  · simp only [zero, pow_zero, Finset.prod_const_one, star_one, mul_one, v, Pi.star_apply,
      Pi.single_eq_same, star_star, pureCoord]
    rw [← mul_assoc, div_mul_cancel₀ _ ne]
  · intro i _ hi
    simp [v, Pi.single_eq_of_ne hi]
  · simp

end SphereCalculus

#print axioms SphereCalculus.holo_mono
