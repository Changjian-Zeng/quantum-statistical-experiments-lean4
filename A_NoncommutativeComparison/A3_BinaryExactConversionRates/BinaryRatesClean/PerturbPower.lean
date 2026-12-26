import PerturbBase

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory RayForms CongruentForms
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 600000

variable {D : Type} [Fintype D] [DecidableEq D]

theorem perturb_power {A F : Sq D} (hA : A.PosDef) {a : ℝ} (_ha : 0 < a)
    (h : F * A * Fᴴ ≤ a • A) (n : ℕ) :
    symAct F n * symAct A n * (symAct F n)ᴴ ≤ a ^ n • symAct A n :=
  symAct_order hA h n

theorem perturb_unit {u : D → ℂ} (hu : star u ⬝ᵥ u = 1) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    (symAct (effect u + z • (1 - effect u)) n)ᴴ *
      symAct (effect u + z • (1 - effect u)) n = 1 := by
  have ph : (effect u)ᴴ = effect u := (vecProj_isHermitian u).eq
  have pp : effect u * effect u = effect u := by
    rw [effect, vecMulVec_mul_vecMulVec, hu, one_smul]
  have pe : effect u * (1 - effect u) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, pp, sub_self]
  have ep : (1 - effect u) * effect u = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, pp, sub_self]
  have ee : (1 - effect u) * (1 - effect u) = 1 - effect u := by
    rw [Matrix.sub_mul, Matrix.one_mul, pe, sub_zero]
  have zz : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz,
      one_pow, Complex.ofReal_one]
  rw [symAct_star, symAct_mul, conjTranspose_add, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_one, ph, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, pp,
    Matrix.mul_smul, pe, smul_zero, add_zero, Matrix.smul_mul, ep, smul_zero, zero_add,
    Matrix.smul_mul, Matrix.mul_smul, ee, smul_smul, zz, one_smul, add_sub_cancel, symAct_one]

end NearForms

#print axioms NearForms.perturb_power
#print axioms NearForms.perturb_unit
