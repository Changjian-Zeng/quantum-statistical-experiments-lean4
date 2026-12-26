import SphereTransport

noncomputable section
namespace CircleLimits
open Matrix QCert MeasureTheory
open scoped MatrixOrder ComplexOrder

theorem invariant_null {D : Type} [Fintype D] [DecidableEq D]
    {μ : Measure (D → ℂ)} [IsProbabilityMeasure μ] (s : AngularLaw μ)
    {A : Sq D} (h : A.PosDef) {S : Set (D → ℂ)} (b : MeasurableSet S)
    {r : ℝ} (q : r ≠ 1)
    (iv : ∀ z, star z ⬝ᵥ z = 1 → (direction A z ∈ S ↔ z ∈ S))
    (f : ∀ z, star z ⬝ᵥ z = 1 → z ∈ S → density A z = r) :
    μ S = 0 := by
  let g := S.indicator (fun _ => (1 : ℝ))
  have gm : Measurable g := measurable_const.indicator b
  have gi : Integrable g μ := (integrable_const (1 : ℝ)).indicator b
  have inv : (fun z => g (direction A z)) =ᵐ[μ] g := by
    filter_upwards [s.unit] with z uz
    by_cases hz : z ∈ S
    · simp [g, hz, (iv z uz).mpr hz]
    · simp [g, hz, mt (iv z uz).mp hz]
  have den : (fun z => g z * density A z) =ᵐ[μ] (fun z => g z * r) := by
    filter_upwards [s.unit] with z uz
    by_cases hz : z ∈ S
    · rw [f z uz hz]
    · simp [g, hz]
  have eq := (s.change A h g gm (gi.congr inv.symm)).2
  rw [integral_congr_ae den, integral_congr_ae inv, integral_mul_const,
    show (∫ z, g z ∂μ) = μ.real S from integral_indicator_one b] at eq
  apply (measureReal_eq_zero_iff (measure_ne_top μ S)).mp
  by_contra ne
  exact q (mul_left_cancel₀ ne (eq.trans (mul_one _).symm))

end CircleLimits

#print axioms CircleLimits.invariant_null
