import GramIntegral
import SphereGramPositive

noncomputable section
namespace SphereMoments
open Matrix QCert CongruentForms CircleLimits MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem density_pos {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {f : (D → ℂ) → ℝ} {m : ℕ} (p : 0 < m)
    (a : ∀ z, star z ⬝ᵥ z = 1 → 0 < f z)
    (i : Integrable (fun z => f z • powerGram m z) (directions D)) :
    (densityGram f m).PosDef := by
  have h := gram_hermitian f m
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨h, ?_⟩
  intro v hv
  obtain ⟨j, e⟩ := gram_integral i v
  exact Complex.pos_iff.mpr ⟨(weighted_positive p hv a j).trans_eq e.symm,
    (h.im_star_dotProduct_mulVec_self v).symm⟩

end SphereMoments

#print axioms SphereMoments.density_pos
