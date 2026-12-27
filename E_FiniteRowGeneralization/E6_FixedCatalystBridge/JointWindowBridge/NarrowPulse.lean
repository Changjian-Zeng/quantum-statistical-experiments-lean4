import TraceFamily

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Metric Filter Topology
open scoped Matrix.Norms.L2Operator

variable {d h : ℕ} {b : ℝ → ℝ}

def narrowPulse (X : Fin h → Space d) (a j : Fin h) (b : ℝ → ℝ) (u : ℝ) : Space d :=
  b u • siteVector X a j (fun _ => 1) u

theorem narrow_pulse (X : Fin h → Space d) (a : Fin h) :
    rowTurns X a ⊆ closure {M | ∃ (j : Fin h) (b : ℝ → ℝ),
      Continuous b ∧ HasCompactSupport b ∧ (∀ u, 0 ≤ b u) ∧
      M = ∫ u, b u • siteVector X a j (fun _ => 1) u} := by
  rintro M ⟨_, ⟨j, rfl⟩, t, rfl⟩
  let v := siteVector X a j (fun _ => 1)
  have h : Continuous v := pulseLog_site_continuous X a j
  have e : (turn (anchor (X a)) t)ᴴ * direction (X a) (X j) * turn (anchor (X a)) t =
      v t := by
    simp only [v, siteVector, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [e, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hg⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := t)) (ε/2) (half_pos hε)
  let B : ContDiffBump t := ⟨δ/2, δ, half_pos hδ, half_lt_self hδ⟩
  refine ⟨∫ u, B.normed volume u • v u,
    ⟨j, B.normed volume, B.continuous_normed, B.hasCompactSupport_normed,
      fun _ => B.nonneg_normed _, rfl⟩, ?_⟩
  rw [dist_comm]
  exact (bump_average B h (fun _ hu => (hg (Metric.mem_ball.mp hu)).le)).trans_lt
    (half_lt_self hε)

theorem narrow_data (X : Fin h → Space d) (a j : Fin h)
    (hc : Continuous b) (hk : HasCompactSupport b) :
    Measurable (narrowPulse X a j b) ∧
    (∃ B : ℝ, ∀ u, ‖narrowPulse X a j b u‖ ≤ B) ∧
    (∀ u, (narrowPulse X a j b u).IsHermitian) ∧
    (∀ u ∉ tsupport b, narrowPulse X a j b u = 0) ∧
    (∫ u, narrowPulse X a j b u).IsHermitian := by
  have he : Continuous (narrowPulse X a j b) :=
    hc.smul (pulseLog_site_continuous X a j)
  have ht : HasCompactSupport (narrowPulse X a j b) :=
    hk.smul_right (f' := siteVector X a j (fun _ => 1))
  have hh (u : ℝ) : (narrowPulse X a j b u).IsHermitian :=
    (pulseLog_site_hermitian X a j u).smul (star_trivial (b u))
  refine ⟨he.measurable, ht.exists_bound_of_continuous he, hh, ?_, ?_⟩
  · intro u hu
    rw [narrowPulse, image_eq_zero_of_notMem_tsupport hu, zero_smul]
  · change (starL' ℝ : Space d ≃L[ℝ] Space d) (∫ u, narrowPulse X a j b u) = _
    rw [← ContinuousLinearEquiv.integral_comp_comm]
    exact integral_congr_ae (Eventually.of_forall fun u => (hh u).eq)

theorem narrow_scale (hc : Continuous b) (hk : HasCompactSupport b) (hn : ∀ u, 0 ≤ b u) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ u, s * b u ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuous hc
  have he : Tendsto (fun s : ℝ => s * B) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using h.mul_const B
  filter_upwards [self_mem_nhdsWithin, he.eventually (gt_mem_nhds zero_lt_one)] with s hs hv
  intro u
  have hp : 0 < s := hs
  have hle : b u ≤ B := (Real.le_norm_self _).trans (hB u)
  exact ⟨mul_nonneg hp.le (hn u), (mul_le_mul_of_nonneg_left hle hp.le).trans hv.le⟩

end LieMemory
