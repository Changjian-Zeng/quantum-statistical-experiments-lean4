import SphereData

noncomputable section
namespace CircleLimits
open Matrix QCert CongruentForms QuantumCommon
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {D : Type} [Fintype D] [DecidableEq D] {A : Sq D} {z : D → ℂ}

def shifted (A : Sq D) (z : D → ℂ) : D → ℂ :=
  CFC.sqrt (A⁻¹) *ᵥ z

theorem shifted_quad (h : A.PosDef) (u : star z ⬝ᵥ z = 1) : quad A (shifted A z) = 1 := by
  let R := CFC.sqrt (A⁻¹)
  have e : R * (R * A) = 1 := by
    rw [← Matrix.mul_assoc, show R * R = A⁻¹ from CFC.sqrt_mul_sqrt_self _ h.inv.posSemidef.nonneg,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp h.isUnit)]
  have gram : Rᴴ * A * R = 1 := by
    rw [show Rᴴ = R from form_root_self _]
    exact mul_eq_one_comm.mp e
  change (star (R *ᵥ z) ⬝ᵥ (A *ᵥ (R *ᵥ z))).re = 1
  rw [mulVec_mulVec, ← jdGram_pull, ← Matrix.mul_assoc, gram, one_mulVec, u, Complex.one_re]

def normalFactor (A : Sq D) (z : D → ℂ) : ℝ :=
  (Real.sqrt (star (shifted A z) ⬝ᵥ shifted A z).re)⁻¹

theorem shifted_mass (h : A.PosDef) (u : star z ⬝ᵥ z = 1) :
    0 < star (shifted A z) ⬝ᵥ shifted A z := by
  apply Matrix.dotProduct_star_self_pos_iff.mpr
  intro zero
  have e := shifted_quad h u
  simp [zero, quad] at e

theorem normal_pos (h : A.PosDef) (u : star z ⬝ᵥ z = 1) : 0 < normalFactor A z :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Complex.pos_iff.mp (shifted_mass h u)).1)

theorem normal_unit (h : A.PosDef) (u : star z ⬝ᵥ z = 1) :
    star (normalFactor A z • shifted A z) ⬝ᵥ (normalFactor A z • shifted A z) = 1 := by
  let c := star (shifted A z) ⬝ᵥ shifted A z
  have pos : 0 < c := shifted_mass h u
  obtain ⟨p, real⟩ := Complex.pos_iff.mp pos
  have coe : (c.re : ℂ) = c := Complex.ext rfl real
  have sq : normalFactor A z * normalFactor A z = c.re⁻¹ := by
    change (Real.sqrt c.re)⁻¹ * (Real.sqrt c.re)⁻¹ = _
    rw [← mul_inv, Real.mul_self_sqrt p.le]
  rw [star_smul, star_trivial, smul_dotProduct, dotProduct_smul, smul_smul, sq,
    ← Complex.coe_smul, smul_eq_mul, Complex.ofReal_inv, coe]
  exact inv_mul_cancel₀ pos.ne'

end CircleLimits
#print axioms CircleLimits.shifted
#print axioms CircleLimits.shifted_quad
#print axioms CircleLimits.normalFactor
#print axioms CircleLimits.shifted_mass
#print axioms CircleLimits.normal_pos
#print axioms CircleLimits.normal_unit
