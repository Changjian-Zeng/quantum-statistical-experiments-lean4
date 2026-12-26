import SymEvaluation
import TiltGram

noncomputable section

namespace SphereMoments

open Matrix QCert CongruentForms CircleLimits RayForms

variable {D : Type} [Fintype D] [DecidableEq D]

theorem residual_form (z : D → ℂ) (m : ℕ) (v w : ↥(typeSet D m) → ℂ) (a b : ℝ) :
    amplitude z m ((symColumn D m *ᵥ w) + (a : ℂ) • (symColumn D m *ᵥ v)) -
        b * amplitude z m (symColumn D m *ᵥ v) =
      ‖star w ⬝ᵥ pureCoord m z‖ ^ 2 +
        2 * a * (star w ⬝ᵥ (powerGram m z *ᵥ v)).re +
        (a ^ 2 - b) * ‖star v ⬝ᵥ pureCoord m z‖ ^ 2 := by
  have cross : star w ⬝ᵥ (powerGram m z *ᵥ v) =
      (star w ⬝ᵥ pureCoord m z) * star (star v ⬝ᵥ pureCoord m z) := by
    rw [powerGram, vecMulVec_mulVec, dotProduct_smul, ← star_dotProduct (pureCoord m z) v]
    rfl
  rw [cross, sym_amplitude, amplitude, star_add, star_smul, add_dotProduct, smul_dotProduct,
    sym_dot, sym_dot, smul_eq_mul]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
    Complex.conj_ofReal, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end SphereMoments

#print axioms SphereMoments.residual_form
