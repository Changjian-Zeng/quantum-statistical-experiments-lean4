import RayContact

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory RayForms
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 750000

variable {D E : Type} [Fintype D] [Fintype E]

theorem perturb_scale (U : Matrix E D ℂ) (F : Sq D) {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a⁻¹ • (U * F))ᴴ * (Real.sqrt a⁻¹ • (U * F)) =
      (1 / a) • ((U * F)ᴴ * (U * F)) := by
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt (inv_pos.mpr ha).le, one_div]

theorem perturb_contact (U : Matrix E D ℂ) (x : D → ℂ) :
    (U * effect x)ᴴ * (U * effect x) =
      (∑ i, ‖(U *ᵥ x) i‖ ^ 2 : ℝ) • effect x := by
  rw [← contact_gram U x, conjTranspose_mul,
    (show (effect x)ᴴ = effect x from (vecProj_isHermitian x).eq)]
  simp only [Matrix.mul_assoc]

variable [DecidableEq D]

theorem perturb_contract {U : Matrix E D ℂ} (hu : Uᴴ * U ≤ 1) (F : Sq D) :
    (U * F)ᴴ * (U * F) ≤ Fᴴ * F := by
  have p := (Matrix.le_iff.mp hu).conjTranspose_mul_mul_same F
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.le_iff] at p
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using p

theorem perturb_project {x : D → ℂ} (hx : star x ⬝ᵥ x = 1) :
    (effect x)ᴴ * effect x ≤ 1 := by
  have ph : (effect x)ᴴ = effect x := (vecProj_isHermitian x).eq
  have pp : effect x * effect x = effect x := by
    rw [effect, vecMulVec_mul_vecMulVec, hx, one_smul]
  have p := Matrix.posSemidef_conjTranspose_mul_self (1 - effect x)
  rw [conjTranspose_sub, conjTranspose_one, ph, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, pp, sub_self, sub_zero] at p
  rw [ph, pp]
  exact Matrix.le_iff.mpr p

end NearForms

#print axioms NearForms.perturb_scale
#print axioms NearForms.perturb_contact
#print axioms NearForms.perturb_contract
#print axioms NearForms.perturb_project
