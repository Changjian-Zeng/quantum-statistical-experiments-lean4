import Tensor
import Diag

/-! Simultaneous congruence of two positive definite matrices. The
change of basis need not preserve the inner product. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder

theorem exists_congruence_pair {I : Type} [Fintype I] [DecidableEq I]
    {A B : QCert.Sq I} (ha : A.PosDef) (hb : B.PosDef) :
    ∃ (V : QCert.Sq I) (d : I → ℝ), IsUnit V ∧ (∀ i, 0 < d i) ∧
      A = V * Vᴴ ∧ B = V * Matrix.diagonal (fun i => (d i : ℂ)) * Vᴴ := by
  let P := mpow A (1/2)
  have hp : P.PosDef := mpow_posDef ha _
  have hp2 : P * Pᴴ = A := by
    rw [hp.1.eq]
    unfold P
    rw [← mpow_add ha, show (1:ℝ)/2+1/2 = 1 by norm_num, mpow_one ha]
  have hpi : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (P.isUnit_iff_isUnit_det.mp hp.isUnit)
  let H := P⁻¹ * B * (P⁻¹)ᴴ
  have hh : H.PosDef := by
    unfold H
    rw [← Matrix.star_eq_conjTranspose]
    exact hp.inv.isUnit.posDef_star_right_conjugate_iff.mpr hb
  let U : QCert.Sq I := hh.1.eigenvectorUnitary
  have hu : IsUnit U := Unitary.isUnit_coe (U := hh.1.eigenvectorUnitary)
  have hu' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hh.1.eigenvectorUnitary
  have hb' : P * H * Pᴴ = B := by
    have hpi' : (P⁻¹)ᴴ * Pᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hpi, Matrix.conjTranspose_one]
    unfold H
    rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hpi, Matrix.one_mul,
      Matrix.mul_assoc, hpi', Matrix.mul_one]
  refine ⟨P * U, hh.1.eigenvalues, hp.isUnit.mul hu, hh.eigenvalues_pos, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc P U,
      hu', Matrix.mul_one, hp2]
  · calc
      B = P * H * Pᴴ := hb'.symm
      _ = P * (U * realDiag hh.1.eigenvalues * Uᴴ) * Pᴴ :=
        congrArg (fun M => P * M * Pᴴ) (spec_eq hh.1)
      _ = _ := by
        rw [Matrix.conjTranspose_mul]
        simp only [realDiag, Matrix.mul_assoc]

end QuantumCommon

