import SphereData

noncomputable section
namespace CircleLimits
open Matrix MeasureTheory QCert

theorem sphere_compare {D : Type} [Fintype D] [DecidableEq D] {μ : Measure (D → ℂ)}
    (s : SphereLaw μ) {A : Sq D} {m : ℕ} {j : (Fin m → D) → ℂ}
    {b : (D → ℂ) → ℝ} {K : ℝ} (hK : 0 < K)
    (pos : ∀ z, star z ⬝ᵥ z = 1 → 0 < b z) (lo : ∀ z, b z ≤ quad A z)
    (hi : ∀ z, star z ⬝ᵥ z = 1 → density A z ≤ K) :
    ∀ᵐ z ∂μ, ellipsoid A m j z ≤ K * (amplitude z m j / b z ^ m) := by
  filter_upwards [s.unit] with z hz
  have bp := pos z hz
  have qp := bp.trans_le (lo z)
  have amp : 0 ≤ amplitude z m j := sq_nonneg _
  rw [ellipsoid, mul_comm]
  exact mul_le_mul (hi z hz)
    (div_le_div_of_nonneg_left amp (pow_pos bp m) (pow_le_pow_left₀ bp.le (lo z) m))
    (div_nonneg amp (pow_nonneg qp.le _)) hK.le

end CircleLimits
#print axioms CircleLimits.sphere_compare
