import ShiftSelect

noncomputable section

namespace SphereCalculus
open SphereMoments Filter Topology MeasureTheory Set Metric
set_option maxHeartbeats 1200000

theorem shift_limit {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (K : (Unit → ℂ) → (I → ℝ) → ℝ) (c : Continuous (Function.uncurry K)) (a : ℝ)
    (l : ∀ g : I → (Unit → ℂ) → ℝ, (∀ i, Continuous (g i)) →
      (∀ i w, g i w ∈ Set.Icc (0 : ℝ) 1) →
      a ≤ ∫ w, K w (fun i => g i w) ∂directions Unit) :
    a ≤ ∫ w, Finset.univ.inf' Finset.univ_nonempty
      (fun i : I => K w (fun j => if j = i then 1 else 0)) ∂directions Unit := by
  let _ := directions_prob Unit
  let _ : CompactSpace (Shell Unit) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let v (i j : I) : ℝ := if j = i then 1 else 0
  let f (i : I) (w : Unit → ℂ) := K w (v i)
  have cf (i) : Continuous (f i) :=
    c.comp (continuous_id.prodMk (continuous_const (y := v i)))
  obtain ⟨g, cg, bg, sg⟩ := shift_select f cf Finset.univ Finset.univ_nonempty
  let F (n : ℕ) (w : Unit → ℂ) := K w (fun i => g n i w)
  let m (w : Unit → ℂ) := Finset.univ.inf' Finset.univ_nonempty (fun i => f i w)
  have cf' (n) : Continuous (F n) :=
    c.comp (continuous_id.prodMk (continuous_pi (fun i => cg n i)))
  have box : IsCompact (Icc (0 : I → ℝ) 1) := isCompact_Icc
  have compact := (isCompact_range (shell_continuous (D := Unit))).prod box
  obtain ⟨C, bound⟩ := compact.exists_bound_of_continuousOn c.continuousOn
  have hb (n) : ∀ᵐ w ∂directions Unit, ‖F n w‖ ≤ C := by
    filter_upwards [directions_unit Unit] with w hw
    have mem : WithLp.toLp 2 w ∈ sphere (0 : Space Unit) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, ← ray_norm, WithLp.ofLp_toLp, hw,
        Complex.one_re, Real.sqrt_one]
    exact bound (w, fun i => g n i w)
      ⟨⟨⟨_, mem⟩, rfl⟩, fun i => (bg n i w).1, fun i => (bg n i w).2⟩
  have hl : ∀ᵐ w ∂directions Unit, Tendsto (fun n => F n w) atTop (𝓝 (m w)) := by
    filter_upwards [sg] with w sw
    obtain ⟨i, _, hi, hv⟩ := sw
    have tv : Tendsto (fun n j => g n j w) atTop (𝓝 (v i)) :=
      tendsto_pi_nhds.mpr fun j => hv j (Finset.mem_univ _)
    rw [show m w = f i w from hi.symm]
    exact (c.tendsto (w, v i)).comp (tendsto_const_nhds.prodMk_nhds tv)
  have lim := tendsto_integral_of_dominated_convergence (F := F) (f := m) (fun _ => C)
    (fun n => (cf' n).aestronglyMeasurable) (integrable_const C) hb hl
  exact ge_of_tendsto lim (Eventually.of_forall fun n => l (g n) (cg n) (bg n))

end SphereCalculus

#print axioms SphereCalculus.shift_limit
