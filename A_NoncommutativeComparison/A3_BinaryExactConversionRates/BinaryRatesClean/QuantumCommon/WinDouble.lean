import QuantumCommon.WinPair
import QuantumCommon.WinLift
import QuantumCommon.WinTransfer
import QuantumCommon.WinMirror

/-! Spectral compression after adjoining the fixed two-dimensional pair. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000

variable {U I : Type} [Fintype U] [DecidableEq U] {A : Sq U}

omit [Fintype U] [DecidableEq U] in
theorem winDouble_effect (J : Matrix U I ℂ) (u : U) (j : Fin 2) :
    binEffects (winLift J binTwoE) (u,j) = (1/2:ℝ) • binEffects J u := by
  ext a b
  simp only [binEffects, vecMulVec_apply, Pi.star_apply, winLift, of_apply, star_mul,
    Matrix.smul_apply, Complex.real_smul]
  rw [← binTwoE_weight j]
  ring

theorem winDouble_value {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    (2*t) * ((x*winD 0 + t)⁻¹ * (1/2) + (x*winD 1 + t)⁻¹ * (1/2)) =
      winDouble (x⁻¹ * (17/16*t)) := by
  simp only [winD, Matrix.cons_val_zero, Matrix.cons_val_one, winDouble, binG]
  field_simp

theorem winDouble_diag {x : U → ℝ} (hx : ∀ i, 0 < x i) (J : Matrix U I ℂ)
    {t : ℝ} (ht : 0 < t) :
    (2*t) • ((winLift J binTwoE)ᴴ * (realDiag (binTwoLift x winD) + t • 1)⁻¹ *
      winLift J binTwoE) =
    binEval (binEffects J) (fun i => winDouble ((x i)⁻¹ * (17/16*t))) := by
  rw [binScalar_resolvent _ (binTwoPos hx winD_pos) ht]
  simp only [binEval, Fintype.sum_prod_type]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, winDouble_effect, winDouble_effect, smul_smul, smul_smul,
    ← add_smul, smul_smul, ← winDouble_value (hx i) ht]
  rfl

omit [DecidableEq U] in
theorem winDouble_lift (H : Sq U) (J : Matrix U I ℂ) :
    winLift (H * J) binTwoE = (H ⊗ₖ (1 : Sq (Fin 2))) * winLift J binTwoE := by
  ext ⟨u,k⟩ i
  simp [winLift, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_mul, mul_assoc]

theorem winDouble_spec (hA : A.PosDef) (J : Matrix U I ℂ) {t : ℝ} (ht : 0 < t) :
    (2*t) • ((winLift J binTwoE)ᴴ * (A ⊗ₖ realDiag winD + t • 1)⁻¹ *
      winLift J binTwoE) = winEval hA J winDouble ((17/16)*t) := by
  let H : Sq U := hA.1.eigenvectorUnitary
  let D := H ⊗ₖ (1 : Sq (Fin 2))
  have e : H * Hᴴ = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have f : Hᴴ * H = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have ed : D * Dᴴ = 1 := by
    unfold D
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, e, conjTranspose_one,
      Matrix.one_mul, one_kronecker_one]
  have fd : Dᴴ * D = 1 := by
    unfold D
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, f, conjTranspose_one,
      Matrix.one_mul, one_kronecker_one]
  have h : A ⊗ₖ realDiag winD + t • 1 =
      D * (realDiag (binTwoLift hA.1.eigenvalues winD) + t • 1) * Dᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ed]
    unfold D
    rw [binTwoDiag, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ← spec_eq hA.1]
  have hl : winLift (Hᴴ * J) binTwoE = Dᴴ * winLift J binTwoE := by
    unfold D
    rw [winDouble_lift, conjTranspose_kronecker, conjTranspose_one]
  unfold winEval
  rw [← winDouble_diag hA.eigenvalues_pos (Hᴴ * J) ht, hl, h, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, Matrix.inv_eq_right_inv ed, Matrix.inv_eq_right_inv fd]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end QuantumCommon
