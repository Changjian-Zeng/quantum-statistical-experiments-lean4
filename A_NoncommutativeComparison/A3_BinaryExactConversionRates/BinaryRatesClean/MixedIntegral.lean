import GramIntegral

noncomputable section
namespace SphereMoments
open Matrix QCert CongruentForms MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem mixed_integral {D : Type} [Fintype D] [DecidableEq D]
    {f : (D → ℂ) → ℝ} {m : ℕ}
    (i : Integrable (fun z => f z • powerGram m z) (directions D))
    (v w : ↥(typeSet D m) → ℂ) :
    Integrable (fun z => f z * (star w ⬝ᵥ (powerGram m z *ᵥ v)).re) (directions D) ∧
      (star w ⬝ᵥ (densityGram f m *ᵥ v)).re =
        ∫ z, f z * (star w ⬝ᵥ (powerGram m z *ᵥ v)).re ∂directions D := by
  let q : Sq (↥(typeSet D m)) →ₗ[ℝ] ℝ :=
    { toFun := fun M => (star w ⬝ᵥ (M *ᵥ v)).re
      map_add' := by
        intro M N
        simp only [add_mulVec, dotProduct_add, Complex.add_re]
      map_smul' := by
        intro c M
        change (star w ⬝ᵥ ((c • M) *ᵥ v)).re = c * (star w ⬝ᵥ (M *ᵥ v)).re
        rw [smul_mulVec, dotProduct_smul, ← Complex.coe_smul, smul_eq_mul,
          Complex.re_ofReal_mul] }
  have e : (fun z => f z * (star w ⬝ᵥ (powerGram m z *ᵥ v)).re) =
      (fun z => q.toContinuousLinearMap (f z • powerGram m z)) := by
    funext z
    rw [map_smul, smul_eq_mul]
    rfl
  rw [e]
  exact ⟨q.toContinuousLinearMap.integrable_comp i,
    (q.toContinuousLinearMap.integral_comp_comm i).symm⟩

end SphereMoments

#print axioms SphereMoments.mixed_integral
