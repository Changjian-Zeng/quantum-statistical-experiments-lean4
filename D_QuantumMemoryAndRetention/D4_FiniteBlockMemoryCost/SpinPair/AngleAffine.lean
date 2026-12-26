import AiryMomentDiff

noncomputable section
namespace AngleAffine
open Real AiryEquation

theorem moment_one (a : ℝ) : moment 1 a = velocity a := by
  have e := (differentiate 0 a).deriv
  rw [funext moment_zero,(ode.1 a).deriv] at e
  exact e.symm

theorem moment_two (a : ℝ) : moment 2 a = a*value a := by
  have e := (differentiate 1 a).deriv
  rw [funext moment_one,(ode.2 a).deriv] at e
  exact e.symm

theorem moment_three (a : ℝ) : moment 3 a = value a + a*velocity a := by
  have e := (differentiate 2 a).deriv
  have f : HasDerivAt (fun x => x*value x) (value a+a*velocity a) a := by
    simpa only [one_mul] using! (hasDerivAt_id' a).mul (ode.1 a)
  rw [funext moment_two,f.deriv] at e
  exact e.symm

theorem integral_eq (k : ℕ) (a : ℝ) :
    (2*π)⁻¹ * (∫ v : ℝ, (((-1+(v:ℂ)*Complex.I)^k) *
      Complex.exp (-((-1+(v:ℂ)*Complex.I)^3)/3+(a:ℂ)*(-1+(v:ℂ)*Complex.I))).re) =
        iteratedDeriv k value a :=
  moment_eq k a

end AngleAffine