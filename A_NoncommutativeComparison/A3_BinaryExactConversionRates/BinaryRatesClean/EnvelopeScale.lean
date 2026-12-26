import TiltGram

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid ExteriorPowers CircleLimits
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

def QuadraticScale {D : Type} (B : (D → ℂ) → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ z, B (r • z) = r^2 * B z

theorem envelope_scale {L : Type} [Fintype L] {I : Type*} (p : I → L → ℝ)
    (N : I → ∀ W : Packet L, Sq W.D) (W : Packet L) (y : L → ℝ) :
    QuadraticScale (envelope p N W y) := by
  intro r _ z
  change (⨅ i, Real.exp (slope (p i) y) * quad (N i W)⁻¹ (r • z)) =
    r^2 * (⨅ i, Real.exp (slope (p i) y) * quad (N i W)⁻¹ z)
  rw [Real.mul_iInf_of_nonneg (sq_nonneg r)]
  apply iInf_congr
  intro i
  rw [quad_scale, mul_left_comm]

theorem scale_positive {D : Type} [Fintype D] {B : (D → ℂ) → ℝ}
    (s : QuadraticScale B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    {z : D → ℂ} (n : z ≠ 0) : 0 < B z := by
  let c := star z ⬝ᵥ z
  have pos : 0 < c := Matrix.dotProduct_star_self_pos_iff.mpr n
  obtain ⟨l, real⟩ := Complex.pos_iff.mp pos
  let r := (Real.sqrt c.re)⁻¹
  have hp : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr l)
  have coe : (c.re : ℂ) = c := Complex.ext rfl real
  have sq : r * r = c.re⁻¹ := by
    unfold r
    rw [← mul_inv, Real.mul_self_sqrt l.le]
  have unit : star (r • z) ⬝ᵥ (r • z) = 1 := by
    rw [star_smul, star_trivial, smul_dotProduct, dotProduct_smul, smul_smul, sq,
      ← Complex.coe_smul, smul_eq_mul, Complex.ofReal_inv, coe]
    exact inv_mul_cancel₀ pos.ne'
  have good := p _ unit
  rw [s r hp] at good
  exact pos_of_mul_pos_right good (sq_nonneg r)

end SphereMoments

#print axioms SphereMoments.QuadraticScale
#print axioms SphereMoments.envelope_scale
#print axioms SphereMoments.scale_positive
