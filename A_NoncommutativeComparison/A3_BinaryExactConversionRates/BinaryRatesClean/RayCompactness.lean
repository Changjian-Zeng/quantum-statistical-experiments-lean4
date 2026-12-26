import RayTransfer

noncomputable section
namespace CircleLimits
open Matrix Filter Topology

theorem unit_subseq {D : Type} [Fintype D] (v : ℕ → D → ℂ)
    (u : ∀ n, star (v n) ⬝ᵥ v n = 1) :
    ∃ (x : D → ℂ) (φ : ℕ → ℕ), star x ⬝ᵥ x = 1 ∧ StrictMono φ ∧
      Tendsto (fun n => (star (x - v (φ n)) ⬝ᵥ (x - v (φ n))).re) atTop (𝓝 0) := by
  let w : ℕ → EuclideanSpace ℂ D := fun n => WithLp.toLp 2 (v n)
  have form (z : EuclideanSpace ℂ D) :
      (star z.ofLp ⬝ᵥ z.ofLp).re = ‖z‖ ^ 2 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) z
  have sphere (n : ℕ) : w n ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have sq : ‖w n‖ ^ 2 = 1 :=
      (form (w n)).symm.trans (congrArg Complex.re (u n))
    exact (sq_eq_one_iff.mp sq).resolve_right (by linarith [norm_nonneg (w n)])
  obtain ⟨z, hz, φ, mono, lim⟩ := (isCompact_sphere 0 1).tendsto_subseq sphere
  refine ⟨z.ofLp, φ, ?_, mono, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hz, RCLike.ofReal_one, one_pow]
  · have t := ((tendsto_const_nhds (x := z)).sub lim).norm.pow 2
    rw [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at t
    simp only [← form, WithLp.ofLp_sub, Function.comp_apply, w] at t
    exact t

end CircleLimits
#print axioms CircleLimits.unit_subseq
