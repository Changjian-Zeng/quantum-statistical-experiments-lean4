import SphereData
import TensorOrder
import RankMoment

noncomputable section
namespace CircleLimits
open Matrix QCert ExteriorPowers MeasureTheory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {D : Type} [Fintype D] [DecidableEq D] {μ : Measure (D → ℂ)}
    {A : Sq D} {x : D → ℂ} {m : ℕ} {j : (Fin m → D) → ℂ}

theorem sphere_ellipsoid_floor (s : SphereLaw μ) (h : A.PosDef) (u : quad A x = 1)
    (p : 0 < m) (v : symmetricWord D m j) (e : amplitude x m j = 1) :
    1 ≤ sizeAt D m * ∫ z, ellipsoid A m j z ∂μ := by
  have b : inverseForm A⁻¹ x = 1 := by
    rw [inverseForm, nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det A).mp h.isUnit)]
    exact u
  have r := (inverse_order h.inv x (show (0 : ℝ) ≤ 1 from zero_le_one)).mpr b.le
  rw [one_smul] at r
  have q := order_component (posSemidef_vecMulVec_self_star x) r m j
  rw [rank_moment, e, (s.moment A h m p j v).2] at q
  exact q

theorem sphere_density_integrable [Nonempty D] (s : SphereLaw μ) (h : A.PosDef)
    (lo : 1 ≤ A) (p : 0 < m) (v : symmetricWord D m j) :
    Integrable (fun z => amplitude z m j * density A z) μ := by
  obtain ⟨l, K, _, _, b⟩ := direction_interval (W := fun _ : Unit => A) (fun _ => h)
  have low : (1 : ℝ) • (1 : Sq D) ≤ A := by simpa using lo
  have c : Continuous (fun z => quad A z ^ m) := by
    simp only [quad, dotProduct, mulVec, Pi.star_apply]
    fun_prop
  have bound : ∀ᵐ z ∂μ, ‖quad A z ^ m‖ ≤ (K*l) ^ m := by
    filter_upwards [s.unit] with z uz
    have nz : 0 ≤ quad A z := zero_le_one.trans (direction_lower low uz)
    rw [Real.norm_of_nonneg (pow_nonneg nz m)]
    exact pow_le_pow_left₀ nz (direction_upper (b ()).2 uz) m
  refine ((s.moment A h m p j v).1.bdd_mul c.aestronglyMeasurable bound).congr ?_
  filter_upwards [s.unit] with z uz
  have nz : 0 < quad A z := one_pos.trans_le (direction_lower low uz)
  rw [ellipsoid, ← mul_assoc, mul_div_cancel₀ _ (pow_pos nz m).ne']

theorem sphere_floor (s : SphereLaw μ) (h : A.PosDef) (lo : 1 ≤ A)
    (u : quad A x = 1) (p : 0 < m) (v : symmetricWord D m j) (e : amplitude x m j = 1) :
    1 ≤ sizeAt D m * (∫ z, amplitude z m j * density A z ∂μ) := by
  have : Nonempty D := by
    by_contra! he
    simp [quad, dotProduct] at u
  refine (sphere_ellipsoid_floor s h u p v e).trans (mul_le_mul_of_nonneg_left ?_
    (show 0 ≤ sizeAt D m from Nat.cast_nonneg _))
  apply integral_mono_ae (s.moment A h m p j v).1 (sphere_density_integrable s h lo p v)
  filter_upwards [s.unit] with z uz
  have q : 1 ≤ quad A z := direction_lower (by rw [one_smul]; exact lo) uz
  have pos : 0 ≤ density A z := div_nonneg
    (Complex.nonneg_iff.mp h.posSemidef.det_nonneg).1 (pow_nonneg (zero_le_one.trans q) _)
  exact mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg _) (one_le_pow₀ q)) pos

end CircleLimits

#print axioms CircleLimits.sphere_ellipsoid_floor
#print axioms CircleLimits.sphere_density_integrable
#print axioms CircleLimits.sphere_floor
