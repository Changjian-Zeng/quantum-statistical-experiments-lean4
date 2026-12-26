import DyadicMass
import KernelDecay
import CircleLebesgue

noncomputable section
namespace LieMemory
open MeasureTheory Metric AddCircle Filter Topology

def diskCone (w : ℂ) (C : ℝ) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ ‖z - w‖ ≤ C * (1 - ‖z‖)}

theorem disk_boundary {f : BoundaryCircle → ℂ} (hf : Integrable f circleLaw)
    (hp : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂circleLaw) = 0) :
    ∀ᵐ s ∂circleLaw, ∀ C : ℝ, 0 ≤ C →
      Tendsto (diskSeries f) (𝓝[diskCone (fourier 1 s) C] (fourier 1 s)) (𝓝 (f s)) := by
  filter_upwards [circle_lebesgue hf] with s hs
  have hi : Integrable (fun t => ‖f t - f s‖) circleLaw := by
    simpa only [Pi.sub_def] using (hf.sub (integrable_const (f s))).norm
  intro C hc
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  have hk : 0 < 2 * (C + 2)^2 := by positivity
  obtain ⟨r, hr, hl⟩ := localized_small hk hi (fun _ => norm_nonneg _) hs hε
  refine ⟨r,hr,fun z hz hzr => ?_⟩
  have hw : ‖(fourier 1 s : ℂ)‖ = 1 := by simp
  have hd := norm_sub_norm_le (fourier 1 s) z
  rw [hw, norm_sub_rev, ← dist_eq_norm] at hd
  rw [dist_eq_norm]
  exact (disk_error_le hc hz.1 hz.2 hf hp).trans_lt (hl _ (sub_pos.mpr hz.1) (hd.trans_lt hzr))

variable {d : ℕ} {G : BoundaryCircle → Space d}

theorem disk_matrix_boundary (hg : CircleAnalytic G) :
    ∀ᵐ s ∂circleLaw, ∀ C : ℝ, 0 ≤ C →
      Tendsto (diskMatrix G) (𝓝[diskCone (fourier 1 s) C] (fourier 1 s)) (𝓝 (G s)) := by
  have all := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    disk_boundary (hg.1 i j) (hg.2 i j)
  filter_upwards [all] with s hs
  intro C hc
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hs i j C hc

end LieMemory
