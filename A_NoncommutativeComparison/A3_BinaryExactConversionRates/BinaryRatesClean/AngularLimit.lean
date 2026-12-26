import SphereTransport

noncomputable section
namespace CircleLimits
open Matrix QCert MeasureTheory Filter Topology
open scoped MatrixOrder ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D]

theorem direction_measurable (A : Sq D) : Measurable (direction A) := by
  have c : Continuous (shifted A) := by
    unfold shifted mulVec dotProduct
    fun_prop
  have d : Continuous (fun z => Real.sqrt (star (shifted A z) ⬝ᵥ shifted A z).re) := by
    unfold dotProduct
    fun_prop
  exact d.measurable.inv.smul c.measurable

theorem angular_limit {μ : Measure (D → ℂ)} [IsProbabilityMeasure μ]
    (s : AngularLaw μ) {A : ℝ → Sq D} (ha : ∀ t, (A t).PosDef)
    {F : (D → ℂ) → ℝ} (mf : Measurable F) {B U : ℝ}
    (bound : ∀ z, star z ⬝ᵥ z = 1 → ‖F z‖ ≤ B)
    (conv : ∀ᵐ z ∂μ, Tendsto (fun t => F (direction (A t) z)) atTop (𝓝 U)) :
    Tendsto (fun t => ∫ z, F z * density (A t) z ∂μ) atTop (𝓝 U) := by
  have me (t : ℝ) : AEStronglyMeasurable (fun z => F (direction (A t) z)) μ :=
    (mf.comp (direction_measurable (A t))).aestronglyMeasurable
  have b (t : ℝ) : ∀ᵐ z ∂μ, ‖F (direction (A t) z)‖ ≤ B :=
    s.unit.mono fun z u => bound _ (normal_unit (ha t) u)
  have hi (t : ℝ) : Integrable (fun z => F (direction (A t) z)) μ :=
    (integrable_const B).mono' (me t) (b t)
  have lim : Tendsto (fun t => ∫ z, F (direction (A t) z) ∂μ) atTop
      (𝓝 (∫ _ : D → ℂ, U ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall me) (Eventually.of_forall b) (integrable_const B) conv
  simp only [integral_const, probReal_univ, one_smul] at lim
  exact lim.congr (fun t => (s.change (A t) (ha t) F mf (hi t)).2.symm)

end CircleLimits

#print axioms CircleLimits.direction_measurable
#print axioms CircleLimits.angular_limit
