import AiryLimit

noncomputable section
namespace AiryTail
open AirySlope Real Filter Topology Asymptotics

variable {A B : ℝ → ℝ}

theorem solution_of_integral (s : equation A B) (h : representation A) : Solution A B :=
  solution_of_tail s (vanishing h) (eventually_positive h)

theorem airy_tail (ha : Differentiable ℝ A) (hb : Differentiable ℝ (deriv A))
    (eq : ∀ t, deriv (deriv A) t = t * A t)
    (h : ∀ᶠ x in atTop, A x = exp (-(2*x*√x)/3) / (2*π) *
      ∫ t : ℝ, exp (-√x * t^2) * cos (t^3/3)) :
    IsEquivalent atTop A (fun x => exp (-(2*x*√x)/3) / (2*√π*√(√x))) ∧
    Tendsto A atTop (𝓝 0) ∧ Solution A (deriv A) ∧
    ∀ x : ℝ, 0 ≤ x →
      let f := fun y => log (A y)
      let u := fun y => -deriv A y / A y
      0 < A x ∧ deriv A x < 0 ∧
      0 < u x ∧ deriv u x = u x ^ 2 - x ∧ 0 < deriv u x ∧ deriv (deriv u) x < 0 ∧
      deriv f x < 0 ∧ deriv (deriv f) x < 0 ∧ 0 < deriv (deriv (deriv f)) x := by
  have s : equation A (deriv A) :=
    ⟨fun t => (ha t).hasDerivAt,fun t => by rw [← eq]; exact (hb t).hasDerivAt⟩
  have data := solution_of_integral s h
  refine ⟨tail_equivalent h,vanishing h,data,fun x hx => ?_⟩
  exact ⟨data.positive x hx,B_negative data hx,
    airy_slope ha hb eq data.positive data.decay hx⟩

end AiryTail
