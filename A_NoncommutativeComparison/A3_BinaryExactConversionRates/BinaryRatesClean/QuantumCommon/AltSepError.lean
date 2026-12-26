import Mathlib.LinearAlgebra.Matrix.Gershgorin
import QuantumCommon.AltSepStrict

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I} {r : ℝ}

/-- Strict diagonal dominance with positive real diagonal on a Hermitian matrix. -/
theorem altPosDef_diagonal (ha : A.IsHermitian)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < (A i i).re) : A.PosDef := by
  apply ha.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hμ : Module.End.HasEigenvalue A.toLin' (ha.eigenvalues i : ℂ) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
    exact spectrum.algebraMap_mem ℂ (ha.eigenvalues_mem_spectrum_real i)
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  rw [mem_closedBall_iff_norm'] at hk
  have he := (Complex.re_le_norm _).trans_lt (hk.trans_lt (h k))
  rw [Complex.sub_re, Complex.ofReal_re] at he
  linarith only [he]

/-- The maximum absolute row sum of the error is strictly less than the
    certified lower bound on the approximating matrix. -/
theorem altPosDef_row_error (ha : A.IsHermitian) (hb : (B - r • (1 : Sq I)).PosSemidef)
    (he : ∀ i, ∑ j, ‖A i j - B i j‖ < r) : A.PosDef := by
  let D := A - (B - r • (1 : Sq I))
  have hd : D.PosDef := by
    apply altPosDef_diagonal (ha.sub hb.1)
    intro i
    have ho : ∑ j ∈ Finset.univ.erase i, ‖D i j‖ =
        ∑ j ∈ Finset.univ.erase i, ‖A i j - B i j‖ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne := (Finset.mem_erase.mp hj).1.symm
      simp [D, hne]
    have hi := he i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hi
    have hd' : (D i i).re = (A i i).re - ((B i i).re - r) := by
      simp [D, Complex.real_smul]
    change ∑ j ∈ Finset.univ.erase i, ‖D i j‖ < (D i i).re
    rw [ho, hd']
    have hbound := Complex.re_le_norm (B i i - A i i)
    rw [Complex.sub_re, norm_sub_rev] at hbound
    linarith only [hi, hbound]
  simpa only [D, sub_add_cancel] using hd.add_posSemidef hb

/-- A Gram factor and entry error bounds suffice without any eigenvalue
    computation on the target matrix. -/
theorem altPosDef_gram_error (ha : A.IsHermitian) (L : Sq I)
    (he : ∀ i, ∑ j, ‖A i j - (Lᴴ * L + r • (1 : Sq I)) i j‖ < r) : A.PosDef := by
  apply altPosDef_row_error ha _ he
  rw [add_sub_cancel_right]
  exact posSemidef_conjTranspose_mul_self L

end QuantumCommon

