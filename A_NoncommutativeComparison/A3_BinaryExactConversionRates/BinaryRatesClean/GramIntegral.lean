import TiltGram

noncomputable section
namespace SphereMoments
open Matrix QCert RayForms CircleLimits CongruentForms MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [DecidableEq D]

theorem gram_hermitian (f : (D → ℂ) → ℝ) (m : ℕ) : (densityGram f m).IsHermitian := by
  let F := fun z => f z • powerGram m z
  let q : Sq (↥(typeSet D m)) →ₗ[ℝ] Sq (↥(typeSet D m)) :=
    { toFun := fun A => Aᴴ
      map_add' := fun A B => conjTranspose_add A B
      map_smul' := by
        intro c A
        change (c • A)ᴴ = c • Aᴴ
        rw [conjTranspose_smul, star_trivial] }
  change (∫ z, F z ∂directions D)ᴴ = _
  by_cases h : Integrable F (directions D)
  · change q.toContinuousLinearMap (∫ z, F z ∂directions D) = ∫ z, F z ∂directions D
    rw [← q.toContinuousLinearMap.integral_comp_comm h]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change (F z)ᴴ = F z
      rw [show F z = f z • powerGram m z from rfl, conjTranspose_smul,
        star_trivial, powerGram, conjTranspose_vecMulVec, star_star]
  · change (∫ z, F z ∂directions D)ᴴ = ∫ z, F z ∂directions D
    rw [integral_undef h, conjTranspose_zero]

theorem gram_integral {f : (D → ℂ) → ℝ} {m : ℕ}
    (i : Integrable (fun z => f z • powerGram m z) (directions D))
    (v : ↥(typeSet D m) → ℂ) :
    Integrable (fun z => f z * ‖star v ⬝ᵥ pureCoord m z‖^2) (directions D) ∧
      quad (densityGram f m) v =
        ∫ z, f z * ‖star v ⬝ᵥ pureCoord m z‖^2 ∂directions D := by
  let q : Sq (↥(typeSet D m)) →ₗ[ℝ] ℝ :=
    { toFun := fun M => quad M v
      map_add' := by
        intro M N
        simp only [quad, add_mulVec, dotProduct_add, Complex.add_re]
      map_smul' := by
        intro c M
        change quad (c • M) v = c * quad M v
        rw [quad, smul_mulVec, dotProduct_smul, ← Complex.coe_smul, smul_eq_mul,
          Complex.re_ofReal_mul, quad] }
  have e : (fun z => f z * ‖star v ⬝ᵥ pureCoord m z‖^2) =
      (fun z => q.toContinuousLinearMap (f z • powerGram m z)) := by
    funext z
    change _ = quad (f z • powerGram m z) v
    rw [quad, smul_mulVec, dotProduct_smul, ← Complex.coe_smul, smul_eq_mul,
      Complex.re_ofReal_mul, powerGram, outer_form]
  rw [e]
  exact ⟨q.toContinuousLinearMap.integrable_comp i, (q.toContinuousLinearMap.integral_comp_comm i).symm⟩

end SphereMoments

#print axioms SphereMoments.gram_hermitian
#print axioms SphereMoments.gram_integral
