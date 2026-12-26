import AxisData

noncomputable section
namespace CircleLimits
open Matrix

theorem unit_bound {D : Type} [Fintype D] {F : (D → ℂ) → ℝ}
    (h : ∀ z, star z ⬝ᵥ z = 1 → ContinuousAt F z) :
    ∃ K : ℝ, ∀ z, star z ⬝ᵥ z = 1 → ‖F z‖ ≤ K := by
  let f : EuclideanSpace ℂ D → (D → ℂ) := WithLp.ofLp
  have cf : Continuous f := PiLp.continuous_ofLp 2 (fun _ : D => ℂ)
  have cont : ContinuousOn (F ∘ f) (Metric.sphere 0 1) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have eq : star z.ofLp ⬝ᵥ z.ofLp = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, hz, RCLike.ofReal_one, one_pow]
    exact ((h (f z) eq).comp cf.continuousAt).continuousWithinAt
  obtain ⟨K, bound⟩ := (isCompact_sphere 0 1).exists_bound_of_continuousOn cont
  refine ⟨K, ?_⟩
  intro z hz
  let v : EuclideanSpace ℂ D := WithLp.toLp 2 z
  have sq : ‖v‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    exact congrArg Complex.re hz
  have mem : v ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (sq_eq_one_iff.mp sq).resolve_right (by linarith [norm_nonneg v])
  exact bound v mem

variable {D : Type} [Fintype D] {B : (D → ℂ) → ℝ}

theorem axial_continuous {x : D → ℂ} (c : Continuous B) (m : ℕ) {z : D → ℂ}
    (p : 0 < B z) : ContinuousAt (axialTest x B m) z := by
  have t : Continuous (fun w : D → ℂ => star x ⬝ᵥ w) := continuous_const.dotProduct continuous_id
  exact (t.norm.pow (2 * m)).continuousAt.div (c.pow m).continuousAt (pow_ne_zero m p.ne')

theorem axial_measurable (x : D → ℂ) (c : Continuous B) (m : ℕ) :
    Measurable (axialTest x B m) := by
  have t : Continuous (fun w : D → ℂ => star x ⬝ᵥ w) := continuous_const.dotProduct continuous_id
  exact (t.norm.pow (2 * m)).measurable.div (c.pow m).measurable

end CircleLimits
#print axioms CircleLimits.unit_bound
#print axioms CircleLimits.axial_continuous
#print axioms CircleLimits.axial_measurable
