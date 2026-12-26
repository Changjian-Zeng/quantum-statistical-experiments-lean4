import JointSmooth
import JumpClosure

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Metric Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff
variable {d h : ℕ} {b : ℝ → ℝ}
theorem smooth_narrow_pulse (X : Fin h → Space d) (a : Fin h) :
    rowTurns X a ⊆ closure {M | ∃ (j : Fin h) (b : ℝ → ℝ),
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ u, 0 ≤ b u) ∧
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
    ⟨j, B.normed volume, B.contDiff_normed, B.hasCompactSupport_normed,
      fun _ => B.nonneg_normed _, rfl⟩, ?_⟩
  rw [dist_comm]
  exact (bump_average B h (fun _ hu => (hg (Metric.mem_ball.mp hu)).le)).trans_lt
    (half_lt_self hε)

theorem smooth_narrow_scale {ε : ℝ} (hε : 0 < ε) (hc : Continuous b) (hk : HasCompactSupport b) (hn : ∀ u, 0 ≤ b u) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ u, s * b u ∈ Set.Icc (0 : ℝ) 1 ∧ s * b u < ε := by
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuous hc
  have he : Tendsto (fun s : ℝ => s * B) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using h.mul_const B
  filter_upwards [self_mem_nhdsWithin, he.eventually (gt_mem_nhds (lt_min zero_lt_one hε))] with s hs hv
  intro u
  have hp : 0 < s := hs
  have hle : b u ≤ B := (Real.le_norm_self _).trans (hB u)
  have ht : s * b u < min 1 ε := (mul_le_mul_of_nonneg_left hle hp.le).trans_lt hv
  exact ⟨⟨mul_nonneg hp.le (hn u),(lt_min_iff.mp ht).1.le⟩,(lt_min_iff.mp ht).2⟩

theorem smooth_pulse_jump (X : Fin h → Space d) (a : Fin h) {ε : ℝ} (he : 0 < ε) :
    rowTurns X a ⊆ closure (jumpDirections (smoothRatios X a ε)) := by
  refine (smooth_narrow_pulse X a).trans (closure_mono ?_)
  rintro M ⟨j,b,hc,hk,hn,rfl⟩
  obtain ⟨hm,⟨C,hb⟩,hh,ho,hi⟩ := narrow_data X a j hc.continuous hk
  let Y := narrowPulse X a j b
  let S := expLine_scaled hm hh hb
  have hs : ∀ u, (S 0).P u = 1 := by
    intro u
    change NormedSpace.exp ((0:ℝ) • Y u) = 1
    rw [zero_smul,NormedSpace.exp_zero]
  refine ⟨hi,(fun s => endRatio (S s)),endRatio_one (S 0) hs,
    (ratio_derivative hk hm hh hb ho).hasDerivWithinAt,?_⟩
  filter_upwards [smooth_narrow_scale he hc.continuous hk hn] with s hscale
  let P : PulseData X a :=
    { K := tsupport b
      Z := fun u => s • Y u
      compact := hk
      measurable := (show Measurable (fun _ : ℝ => s) from measurable_const).smul hm
      bounded := by
        refine ⟨‖s‖ * C,fun u => ?_⟩
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hb u) (norm_nonneg _)
      outside := by
        intro u hu
        unfold Y
        rw [ho u hu,smul_zero]
      legal := by
        intro u
        exact ⟨j,s*b u,(hscale u).1,smul_smul s (b u) _⟩ }
  have smooth : SmoothPulses ε P := by
    refine ⟨Unit,inferInstance,fun _ => j,fun _ u => s * b u,
      fun _ => contDiff_const.mul hc,fun _ => ?_,?_,fun _ => hscale,?_⟩
    · exact tsupport_mul_subset_right (f := fun _ => s) (g := b)
    · intro i k hne
      exact False.elim (hne (Subsingleton.elim _ _))
    · intro t
      simp [P,Y,narrowPulse,smul_smul]
  exact ⟨⟨P,smooth⟩,endRatio_agreement P.line (S s) rfl⟩

end LieMemory
