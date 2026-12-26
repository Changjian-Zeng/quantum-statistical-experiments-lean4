import AxisData

noncomputable section
namespace CircleLimits
open Matrix QCert JointGrid ExteriorPowers

theorem inverse_phase {D : Type} [Fintype D] [DecidableEq D] (A : Sq D)
    (x : D → ℂ) {c : ℂ} (h : ‖c‖ = 1) : inverseForm A (c • x) = inverseForm A x := by
  have unit : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', h, Complex.ofReal_one, one_pow]
  rw [inverseForm, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, unit, one_smul]
  rfl

theorem envelope_phase {L : Type} [Fintype L] {I : Type*} (p : I → L → ℝ)
    (N : I → ∀ W : Packet L, Sq W.D) (W : Packet L) (y : L → ℝ)
    (x : W.D → ℂ) {c : ℂ} (h : ‖c‖ = 1) :
    envelope p N W y (c • x) = envelope p N W y x := by
  simp only [envelope, inverse_phase _ x h]

theorem axial_value {D : Type} [Fintype D] {x : D → ℂ} {B : (D → ℂ) → ℝ}
    (u : star x ⬝ᵥ x = 1) (m : ℕ) {c : ℂ} (h : ‖c‖ = 1) (e : B (c • x) = B x) :
    axialTest x B m (c • x) = (B x ^ m)⁻¹ := by
  rw [axialTest, dotProduct_smul, u, smul_eq_mul, mul_one, h, one_pow, e, one_div]

end CircleLimits

#print axioms CircleLimits.inverse_phase
#print axioms CircleLimits.envelope_phase
#print axioms CircleLimits.axial_value
