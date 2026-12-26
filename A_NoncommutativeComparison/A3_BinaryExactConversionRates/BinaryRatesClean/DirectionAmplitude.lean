import EnvelopeScale
import DirectionAxis

noncomputable section
namespace SphereMoments
open Matrix QCert CircleLimits BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [DecidableEq D] {A : Sq D}

theorem shifted_ne (h : A.PosDef) {z : D → ℂ} (u : star z ⬝ᵥ z = 1) :
    shifted A z ≠ 0 :=
  Matrix.dotProduct_star_self_pos_iff.mp (shifted_mass h u)

theorem direction_amplitude {B : (D → ℂ) → ℝ} (s : QuadraticScale B) (h : A.PosDef)
    {z : D → ℂ} (u : star z ⬝ᵥ z = 1) (m : ℕ) (j : (Fin m → D) → ℂ) :
    amplitude (direction A z) m j / B (direction A z)^m =
      amplitude z m (tensorPowerMat (CFC.sqrt (A⁻¹)) m *ᵥ j) / B (shifted A z)^m := by
  have p := normal_pos h u
  rw [direction, amplitude_scale, s _ p, mul_pow, mul_div_mul_left _ _
    (pow_ne_zero m (pow_ne_zero 2 p.ne'))]
  exact congrArg (· / B (shifted A z)^m)
    (shifted_word (CFC.sqrt_nonneg (A⁻¹)).posSemidef.isHermitian z m j)

end SphereMoments

#print axioms SphereMoments.shifted_ne
#print axioms SphereMoments.direction_amplitude
