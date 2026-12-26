import PositiveCharacters.Scalar
import PositiveCharacters.Bounds
import PositiveCharacters.Signs
import PositiveCharacters.Factor

namespace PositiveCharacters

variable {T : Type*} {F : (T → ℝ) → ℝ}

theorem coordinates (h : Character F)
    (law : (DegreeOne F ∧ (Super F ∨ Sub F)) ∨ (DegreeZero F ∧ Tropical F)) :
    ∃ w : T → ℝ, ∀ i, ∀ a : ℝ, 0 < a → F (axis i a) = a ^ w i := by
  have at_i (i : T) : ∃ a : ℝ, ∀ t : ℝ, 0 < t → F (axis i t) = t ^ a := by
    refine scalar_power (fun t => F (axis i t)) (fun t ht => h.pos _ (axis_pos i ht))
      ?_ (axis_bound h law i)
    intro x hx y hy
    rw [axis_mul,h.mul _ (axis_pos _ hx) _ (axis_pos _ hy)]
  choose w hw using at_i
  exact ⟨w,hw⟩

variable [Fintype T]

/-- For a superadditive character the exponents form a probability vector. -/
theorem super_form (h : Character F) (d : DegreeOne F) (law : Super F) :
    ∃ w : T → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ Formula F w := by
  obtain ⟨w,hw⟩ := coordinates h (.inl ⟨d,.inl law⟩)
  have rep := factorization h hw
  exact ⟨w,super_sign h d law hw,sum_one h d rep,rep⟩

/-- The unique positive coordinate may carry all the mass. -/
theorem sub_form (h : Character F) (d : DegreeOne F) (law : Sub F) :
    ∃ w : T → ℝ, (∀ i j, 0 < w i → 0 < w j → i = j) ∧ ∑ i, w i = 1 ∧ Formula F w := by
  obtain ⟨w,hw⟩ := coordinates h (.inl ⟨d,.inr law⟩)
  have rep := factorization h hw
  exact ⟨w,unique_pos h (.inl ⟨d,law⟩) hw,sum_one h d rep,rep⟩

/-- A constant tropical character has all exponents zero. -/
theorem tropical_form (h : Character F) (d : DegreeZero F) (law : Tropical F) :
    ∃ w : T → ℝ, (∀ i j, 0 < w i → 0 < w j → i = j) ∧ ∑ i, w i = 0 ∧ Formula F w := by
  obtain ⟨w,hw⟩ := coordinates h (.inr ⟨d,law⟩)
  have rep := factorization h hw
  exact ⟨w,unique_pos h (.inr ⟨d,law⟩) hw,sum_zero h d rep,rep⟩

end PositiveCharacters
