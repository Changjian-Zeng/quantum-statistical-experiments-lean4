import AnalyticLift
noncomputable section
namespace SpectralPairs
open Filter Topology

theorem shifted_sqrt {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → g t = Real.sqrt |f (t^2)| := by
  have sqr : AnalyticAt ℝ (fun t : ℝ => t^2) 0 := analyticAt_id.pow 2
  have T : Tendsto (fun t : ℝ => t^2) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t^2) (𝓝 0) (𝓝 ((0:ℝ)^2))
      from sqr.continuousAt)
  by_cases e : ∀ᶠ x in 𝓝 (0:ℝ), f x = 0
  · refine ⟨fun _ => 0,analyticAt_const,?_⟩
    filter_upwards [T.eventually e] with t ht
    simp [ht]
  obtain ⟨k,g,hg,hn,eq⟩ := h.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr e
  have f₁ : AnalyticAt ℝ (fun x => |g x|) 0 := by
    have r := (analytic_sqrt_pos (sq_pos_of_ne_zero hn)).comp
      (f := fun t => g t ^ 2) (hg.pow 2)
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs] using r
  have f₂ : AnalyticAt ℝ (fun x => Real.sqrt |g x|) 0 :=
    (analytic_sqrt_pos (abs_pos.mpr hn)).comp (f := fun x => |g x|) f₁
  refine ⟨fun t => t^k * Real.sqrt |g (t^2)|,
    (analyticAt_id.pow k).mul (f₂.comp_of_eq sqr (by norm_num)),?_⟩
  filter_upwards [T.eventually eq] with t ht hpos
  simp only [sub_zero,smul_eq_mul] at ht
  rw [ht,abs_mul,abs_of_pos (pow_pos (sq_pos_of_ne_zero hpos.ne') k),
    pow_right_comm, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_pos hpos _).le]

end SpectralPairs