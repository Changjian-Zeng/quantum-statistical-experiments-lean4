import QuantumCommon.WinBase

/-! Direct compression of a shifted inverse in the actual spectral basis. -/

noncomputable section
namespace QuantumCommon
open Matrix Finset QCert
open scoped ComplexOrder

variable {U I : Type} [Fintype U] [DecidableEq U]

theorem winSpec {A : Sq U} (hA : A.PosDef) (J : Matrix U I ℂ) {t : ℝ} (ht : 0 < t) :
    t • (Jᴴ * (A + t • 1)⁻¹ * J) =
      binEval (binEffects ((hA.1.eigenvectorUnitary : Sq U)ᴴ * J))
        (fun i => binG ((hA.1.eigenvalues i)⁻¹ * t)) := by
  let L : Sq U := hA.1.eigenvectorUnitary
  have e : L * Lᴴ = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have f : Lᴴ * L = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have h : A + t • 1 = L * (realDiag hA.1.eigenvalues + t • 1) * Lᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, e]
    exact congrArg (fun X => X + t • (1 : Sq U)) (spec_eq hA.1)
  have hr : Jᴴ * (A + t • 1)⁻¹ * J =
      binEval (binEffects (Lᴴ * J)) (fun i => (hA.1.eigenvalues i+t)⁻¹) := by
    rw [← binScalar_resolvent _ hA.eigenvalues_pos ht, h, Matrix.mul_inv_rev,
      Matrix.mul_inv_rev, Matrix.inv_eq_right_inv f, Matrix.inv_eq_right_inv e]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hg (i : U) : binG ((hA.1.eigenvalues i)⁻¹ * t) = t * (hA.1.eigenvalues i + t)⁻¹ := by
    have hp := hA.eigenvalues_pos i
    unfold binG
    field_simp
  rw [hr]
  simp only [L, hg, binEval, mul_smul, smul_sum]

end QuantumCommon
