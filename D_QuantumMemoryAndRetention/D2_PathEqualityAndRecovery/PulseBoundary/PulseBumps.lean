import PulseSites

noncomputable section
namespace LieMemory
open Module Metric Filter Topology MeasureTheory
variable {p : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Fin p → ℝ → F} {Ω : Set ℝ} {x : Fin p → ℝ}

variable [FiniteDimensional ℝ F]

theorem bump_average {y : ℝ} (B : ContDiffBump y) {v : ℝ → F} (hv : Continuous v)
    {r : ℝ} (h : ∀ u ∈ ball y B.rOut, dist (v u) (v y) ≤ r) :
    dist (∫ u, B.normed volume u • v u) (v y) ≤ r := by
  have a : Integrable (fun u => B.normed volume u • v u) volume :=
    (B.continuous_normed.smul hv).integrable_of_hasCompactSupport
      (B.hasCompactSupport_normed.smul_right (f' := v))
  have c : Integrable (fun u => B.normed volume u • v y) volume :=
    B.integrable_normed.smul_const _
  rw [dist_eq_norm]
  have e : (∫ u, B.normed volume u • v u) - v y =
      ∫ u, B.normed volume u • (v u - v y) := by
    simp only [smul_sub,integral_sub a c,B.integral_normed_smul]
  rw [e]
  have q : Integrable (fun u => B.normed volume u * r) volume :=
    B.integrable_normed.mul_const _
  refine (norm_integral_le_of_norm_le q (Eventually.of_forall fun u => ?_)).trans_eq ?_
  · rw [norm_smul,Real.norm_of_nonneg (B.nonneg_normed _)]
    by_cases k : B.normed volume u = 0
    · rw [k,zero_mul,zero_mul]
    have l : u ∈ Function.support (B.normed volume) := k
    rw [B.support_normed_eq] at l
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact h u l) (B.nonneg_normed _)
  rw [integral_mul_const,B.integral_normed,one_mul]

omit [FiniteDimensional ℝ F] in
theorem bump_independent (B : ∀ i, ContDiffBump (x i))
    (h : LinearIndependent ℝ (fun i => ∫ u, (B i).normed volume u • E i u)) :
    LinearIndependent ℝ (fun i => ∫ u, B i u • E i u) := by
  let m := fun i => ∫ u, B i u
  have pos (i) : 0 < m i := (B i).integral_pos
  have q := h.units_smul (fun i => Units.mk0 (m i) (pos i).ne')
  have eq (i) : m i • (∫ u, (B i).normed volume u • E i u) = ∫ u, B i u • E i u := by
    rw [← integral_smul]
    congr 1
    funext u
    rw [smul_smul,ContDiffBump.normed_def]
    change (m i * (B i u / m i)) • _ = _
    rw [mul_div_cancel₀ _ (pos i).ne']
  change LinearIndependent ℝ (fun i => m i • (∫ u, (B i).normed volume u • E i u)) at q
  simpa only [eq] using q

theorem pulse_bumps (op : IsOpen Ω) (hx : ∀ i, x i ∈ Ω)
    (he : ∀ i, Continuous (E i))
    (li : LinearIndependent ℝ (fun i => E i (x i))) :
    ∃ (y : Fin p → ℝ) (B : ∀ i, ContDiffBump (y i)), (∀ i, tsupport (B i) ⊆ Ω) ∧
      Pairwise (fun i j => Disjoint (tsupport (B i)) (tsupport (B j))) ∧
      LinearIndependent ℝ (fun i => ∫ u, B i u • E i u) := by
  obtain ⟨y,inj,mem,h⟩ := distinct_sites op hx he li
  obtain ⟨ρ,hρ,ind⟩ := Metric.mem_nhds_iff.mp h.eventually
  have good : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, ∀ u ∈ ball (y i) δ,
      dist (E i u) (E i (y i)) ≤ ρ/2 := by
    rw [eventually_all]
    intro i
    obtain ⟨ε,hε,b⟩ := Metric.continuousAt_iff.mp ((he i).continuousAt (x := y i)) (ρ/2) (half_pos hρ)
    filter_upwards [(gt_mem_nhds hε : ∀ᶠ δ in 𝓝 (0:ℝ), δ < ε).filter_mono
      nhdsWithin_le_nhds] with δ hδ u hu
    exact (b ((mem_ball.mp hu).trans hδ)).le
  have pos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,u,s,z⟩ := (pos.and (good.and (separated_sites op mem inj))).exists
  let B : ∀ i, ContDiffBump (y i) := fun _ => ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  refine ⟨y,B,fun i => ?_,fun i j ne => ?_,bump_independent B ?_⟩
  · rw [(B i).tsupport_eq]
    exact s i
  · change Disjoint (tsupport (B i)) (tsupport (B j))
    rw [(B i).tsupport_eq,(B j).tsupport_eq]
    exact z ne
  apply ind
  rw [mem_ball,dist_eq_norm,pi_norm_lt_iff hρ]
  intro i
  exact (show ‖(∫ u, (B i).normed volume u • E i u) - E i (y i)‖ ≤ ρ/2 by
    rw [← dist_eq_norm]
    exact bump_average _ (he i) (u i)).trans_lt (half_lt_self hρ)

end LieMemory
