import QuantumSpectral.DominanceDefs
import Mathlib.Analysis.Complex.Circle

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

def shear (z : ℂ) : Space 2 := !![1,0; z,1]

def shearFamily (z : Circle) : Space 2 := shear z * (shear z)ᴴ

@[simp] theorem shear_zero (z : Circle) : shearFamily z 0 0 = 1 := by
  simp [shearFamily, shear, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem shear_entry (z : Circle) : shearFamily z 1 0 = z := by
  simp [shearFamily, shear, Matrix.mul_apply, Fin.sum_univ_two]

theorem shear_positive (z : Circle) : (shearFamily z).PosDef := by
  have det : (shear z).det = 1 := by simp [shear, det_fin_two]
  apply (posSemidef_self_mul_conjTranspose (shear z)).posDef_iff_det_ne_zero.mpr
  rw [det_mul, det_conjTranspose, det, star_one, one_mul]
  exact one_ne_zero

theorem shear_continuous : Continuous shearFamily := by
  have hc : Continuous (fun z : Circle => shear z) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [shear] <;> fun_prop
  exact hc.mul hc.matrix_conjTranspose

end QuantumSpectral
