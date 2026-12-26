import StaticValue
import TiltSmooth

noncomputable section
namespace SphereMoments
open Matrix CircleLimits

variable {D : Type} [Fintype D] {x z : D → ℂ}

def driftVector (x z : D → ℂ) : D → ℂ :=
  -(Fintype.card D : ℂ) • ((star x ⬝ᵥ z) • x - (axisCoord x z : ℂ) • z)

theorem drift_tangent (_u : star x ⬝ᵥ x = 1) (v : star z ⬝ᵥ z = 1) :
    star z ⬝ᵥ driftVector x z = 0 := by
  rw [driftVector, dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    v, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, star_dotProduct z x, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, axisCoord, sub_self, mul_zero]

theorem drift_energy (u : star x ⬝ᵥ x = 1) (v : star z ⬝ᵥ z = 1) :
    (star (driftVector x z) ⬝ᵥ driftVector x z).re =
      (Fintype.card D : ℝ) * bend (Fintype.card D) (axisCoord x z) 0 := by
  let p := axisCoord x z
  let a := star x ⬝ᵥ z
  let d := (Fintype.card D : ℂ)
  have e : star a * a = (p : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  have f : star x ⬝ᵥ driftVector x z = -d * (a - (p : ℂ) * a) := by
    rw [driftVector, dotProduct_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, u, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
  have g : star (driftVector x z) ⬝ᵥ driftVector x z = d * d * (1 - p) * p := by
    change star (-d • (a • x - (p : ℂ) • z)) ⬝ᵥ driftVector x z = _
    rw [star_smul, smul_dotProduct, star_sub, sub_dotProduct, star_smul, star_smul,
      smul_dotProduct, smul_dotProduct, drift_tangent u v, smul_zero, sub_zero, f,
      smul_eq_mul, smul_eq_mul, star_neg, show star d = d by simp [d]]
    calc
      _ = d * d * (1 - p) * (star a * a) := by ring
      _ = _ := by rw [e]
  rw [g, bend, show height (axisCoord x z) 0 = 1 from by simp [height]]
  simp [p, d]
  ring

def slopeVector (x : D → ℂ) (m : ℕ) (j : (Fin m → D) → ℂ) (z : D → ℂ) : D → ℂ :=
  wordEval m j z • driftVector x z

theorem slope_energy (u : star x ⬝ᵥ x = 1) (v : star z ⬝ᵥ z = 1) (m : ℕ)
    (j : (Fin m → D) → ℂ) :
    (star (slopeVector x m j z) ⬝ᵥ slopeVector x m j z).re =
      (Fintype.card D : ℝ) * bend (Fintype.card D) (axisCoord x z) 0 * amplitude z m j := by
  rw [slopeVector, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_comm (star _), Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, drift_energy u v, mul_comm]
  rfl

end SphereMoments

#print axioms SphereMoments.driftVector
#print axioms SphereMoments.drift_tangent
#print axioms SphereMoments.drift_energy
#print axioms SphereMoments.slopeVector
#print axioms SphereMoments.slope_energy
