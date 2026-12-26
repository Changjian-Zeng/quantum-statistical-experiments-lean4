import ShellRadial
import RadialPower
import WordPair

noncomputable section
namespace SphereMoments
open MeasureTheory Set WithLp

theorem radial_word {D : Type} [Fintype D] [Nonempty D] {m : ℕ}
    (a b : Fin m → D) (v : Shell D) :
    (∫ r : Ioi (0 : ℝ), (Real.exp (-‖r.val • v.val‖^2) : ℂ) *
      wordPair a b (r.val • v.val).ofLp ∂Measure.volumeIoiPow (2*Fintype.card D - 1)) =
      ((((Fintype.card D + m - 1).factorial : ℝ) / 2 : ℝ) : ℂ) * wordPair a b (shellVec v) := by
  have e (r : Ioi (0 : ℝ)) : (Real.exp (-‖r.val • v.val‖^2) : ℂ) *
      wordPair a b (r.val • v.val).ofLp =
      ((Real.exp (-r.val^2) * r.val^(2*m) : ℝ) : ℂ) * wordPair a b (shellVec v) := by
    have hr : 0 < r.val := r.property
    have hv : ‖v.val‖ = 1 := by simp
    have s : (r.val • v.val).ofLp = r.val • shellVec v := rfl
    rw [norm_smul, Real.norm_of_nonneg hr.le, hv, mul_one, s, word_pair_scale,
      Complex.ofReal_mul, mul_assoc]
  simp_rw [e]
  rw [integral_mul_const, integral_complex_ofReal, radial_power Fintype.card_pos]

end SphereMoments

#print axioms SphereMoments.radial_word
