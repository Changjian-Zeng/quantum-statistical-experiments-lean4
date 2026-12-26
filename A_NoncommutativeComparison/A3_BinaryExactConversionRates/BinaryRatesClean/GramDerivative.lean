import SphereBase
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
namespace SphereMoments
open Matrix QCert
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem gram_derivative {D : Type} [Fintype D] [DecidableEq D] {G : ℝ → Sq D}
    {t : ℝ} {A : Sq D} (h : (G t).PosDef) (d : HasDerivAt G A t) :
    HasDerivAt (fun s => (G s)⁻¹) (-(G t)⁻¹ * A * (G t)⁻¹) t := by
  have u := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  let V : (Sq D)ˣ := ⟨G t, (G t)⁻¹, Matrix.mul_nonsing_inv _ u, Matrix.nonsing_inv_mul _ u⟩
  have q := (hasFDerivAt_ringInverse (𝕜 := ℝ) V).comp_hasDerivAt_of_eq t d rfl
  rw [show (fun s => (G s)⁻¹) = Ring.inverse ∘ G from
    funext (fun s => Matrix.nonsing_inv_eq_ringInverse _), Matrix.neg_mul, Matrix.neg_mul]
  exact q

end SphereMoments

#print axioms SphereMoments.gram_derivative
