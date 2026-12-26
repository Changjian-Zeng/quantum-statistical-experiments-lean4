import UseFiniteGrid
noncomputable section
namespace ConsumerGrid
open ConsumerShift Real

example (h : ℝ) (m : ℕ) : gridMoment 0 h m = (m : ℝ) * h := by
  simp [gridMoment, moment]

example (s : ℝ) (m : ℕ) : gridMoment s 0 m = 0 := by
  simp [gridMoment, moment]

example (s h : ℝ) : gridMoment s h 0 = 0 := by
  simp [gridMoment, moment]

example (s h : ℝ) (m : ℕ) :
    gridMoment s (-h) m =
      ∑ i : Fin m, Real.exp (s * (i : ℝ) * (-h)) * moment s (-h) := by
  exact gridMoment_sum s (-h) m

theorem no_unconditional_geometric_fraction :
    ¬ (∀ (s h : ℝ) (m : ℕ),
      gridMoment s h m =
        moment s h * ((Real.exp (s * h * (m : ℝ)) - 1) / (Real.exp (s * h) - 1))) := by
  intro h
  have hh := h 0 1 1
  norm_num [gridMoment, moment] at hh

end ConsumerGrid
