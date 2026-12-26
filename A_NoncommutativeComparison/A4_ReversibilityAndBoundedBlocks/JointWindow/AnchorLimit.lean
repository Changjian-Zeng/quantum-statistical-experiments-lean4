import SmoothTests

noncomputable section
namespace JointAnchors
open MeasureTheory Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ} {g : ℝ → E}

theorem pulse_smul_bound (n : ℕ) (x t : ℝ) (u : E) (C : ℝ)
    (h : t ∈ tsupport (pulse n x) → ‖u‖ ≤ C) :
    ‖pulse n x t • u‖ ≤ pulse n x t * C := by
  by_cases h0 : pulse n x t = 0
  · simp [h0]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pulse_nonneg n x t)]
  exact mul_le_mul_of_nonneg_left (h (subset_tsupport (pulse n x) h0)) (pulse_nonneg _ _ _)

theorem eventually_integrable (hg : ContinuousAt g x)
    (hm : AEStronglyMeasurable g volume) :
    ∀ᶠ n in atTop, Integrable (fun t => pulse n x t • g t) volume := by
  let C := ‖g x‖ + 1
  have h : ‖g x‖ < C := lt_add_one _
  have near : {t | ‖g t‖ < C} ∈ 𝓝 x := hg.norm (gt_mem_nhds h)
  filter_upwards [pulse_shrinks _ near] with n hn
  apply ((pulse_integrable n x).mul_const C).mono'
  · exact (pulse_integrable n x).aestronglyMeasurable.smul hm
  exact Eventually.of_forall fun t => pulse_smul_bound n x t (g t) C fun ht =>
    le_of_lt (hn ht)

variable [CompleteSpace E]

theorem average_error {n : ℕ} {ε : ℝ}
    (hi : Integrable (fun t => pulse n x t • g t) volume)
    (he : ∀ t ∈ tsupport (pulse n x), ‖g t - g x‖ ≤ ε) :
    ‖(∫ t, pulse n x t • g t) - g x‖ ≤ ε := by
  have hconst : (∫ t, pulse n x t • g x) = g x :=
    (profile n x).integral_normed_smul volume (g x)
  calc
    _ = ‖∫ t, pulse n x t • g t - pulse n x t • g x‖ := by
      rw [integral_sub hi ((pulse_integrable n x).smul_const _), hconst]
    _ ≤ ∫ t, pulse n x t * ε := by
      apply norm_integral_le_of_norm_le ((pulse_integrable n x).mul_const ε)
      refine Eventually.of_forall fun t => ?_
      rw [← smul_sub]
      exact pulse_smul_bound n x t _ _ (he t)
    _ = ε := by rw [integral_mul_const, pulse_mass, one_mul]

theorem average_limit (hg : ContinuousAt g x)
    (hi : ∀ᶠ n in atTop, Integrable (fun t => pulse n x t • g t) volume) :
    Tendsto (fun n => ∫ t, pulse n x t • g t) atTop (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have near : {t | dist (g t) (g x) < ε / 2} ∈ 𝓝 x :=
    hg (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [pulse_shrinks _ near, hi] with n hn h
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (average_error h ?_) (half_lt_self hε)
  intro t ht
  rw [← dist_eq_norm]
  exact le_of_lt (hn ht)

def variation (n : ℕ) (x : ℝ) (w : ℝ → ℝ) (g : ℝ → E) : E :=
  ∫ t, pulse n x t • (w t • g t)

omit [CompleteSpace E] in
theorem variation_formula (n : ℕ) (x : ℝ) (w : ℝ → ℝ) (g : ℝ → E) :
    variation n x w g = ∫ t, (w t * pulse n x t) • g t := by
  have e (t : ℝ) : (w t * pulse n x t) • g t = pulse n x t • (w t • g t) := by
    rw [mul_comm, mul_smul]
  simp only [variation, e]

theorem variation_limit {w : ℝ → ℝ} (hw : ContinuousAt w x) (hg : ContinuousAt g x)
    (hi : ∀ᶠ n in atTop, Integrable (fun t => (w t * pulse n x t) • g t) volume) :
    Tendsto (fun n => variation n x w g) atTop (𝓝 (w x • g x)) := by
  apply average_limit (g := fun t => w t • g t) (hw.smul hg)
  have e (n : ℕ) (t : ℝ) : (w t * pulse n x t) • g t = pulse n x t • (w t • g t) := by
    rw [mul_comm, mul_smul]
  simpa only [e] using hi

theorem measurable_limit {w : ℝ → ℝ} (hw : Continuous w)
    (hg : ContinuousAt g x) (hm : AEStronglyMeasurable g volume) :
    Tendsto (fun n => variation n x w g) atTop (𝓝 (w x • g x)) := by
  have h : ContinuousAt (fun t => w t • g t) x := hw.continuousAt.smul hg
  exact average_limit h (eventually_integrable h (hw.aestronglyMeasurable.smul hm))


omit [CompleteSpace E] in
theorem weighted_integrable {w : ℝ → ℝ} (hw : Continuous w)
    (hg : ContinuousAt g x) (hm : AEStronglyMeasurable g volume) :
    ∀ᶠ n in atTop, Integrable (fun t => (w t * pulse n x t) • g t) volume := by
  have h : ContinuousAt (fun t => w t • g t) x := hw.continuousAt.smul hg
  have e (n : ℕ) (t : ℝ) : (w t * pulse n x t) • g t = pulse n x t • (w t • g t) := by
    rw [mul_comm, mul_smul]
  simpa only [e] using eventually_integrable h (hw.aestronglyMeasurable.smul hm)

end JointAnchors