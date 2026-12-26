import TaylorTerms
noncomputable section
namespace SpectralPairs
open Filter Topology

variable {I : Type} [Fintype I] {q : I → ℝ}

theorem inner_radius {F : (Option I → ℝ) → ℝ} {p : GermSeries I} {r : ENNReal}
    (h : HasFPowerSeriesOnBall F p 0 r) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ z : Option I → ℝ, (∀ i, |z i| ≤ ρ) → z ∈ Metric.eball 0 r) ∧
      Summable fun n : ℕ => ‖p n‖ * ((Fintype.card (Option I) : ℝ) * ρ)^n := by
  obtain ⟨t,pt,tr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  let c := (Fintype.card (Option I) : ℝ)
  have hc : 1 ≤ c := by unfold c; exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty (Option I))
  have pc := zero_lt_one.trans_le hc
  have tp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by exact_mod_cast pt)
  refine ⟨(t : ℝ)/c,div_pos tp pc,?_,?_⟩
  · intro z hz
    have le : ‖z‖ ≤ (t:ℝ)/c := (pi_norm_le_iff_of_nonneg (div_pos tp pc).le).mpr
      fun i => by simpa using hz i
    rw [Metric.mem_eball,edist_zero_right]
    apply lt_of_le_of_lt _ tr
    exact_mod_cast (show ‖z‖₊ ≤ t by exact_mod_cast le.trans (div_le_self tp.le hc))
  change Summable fun n : ℕ => ‖p n‖ * (c * ((t:ℝ)/c))^n
  rw [mul_div_cancel₀ _ pc.ne']
  exact p.summable_norm_mul_pow (tr.trans_le h.r_le)

theorem argument_small (hq : ∀ i, q i ∈ Set.Ioo (0:ℝ) 1)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ N : ℕ, ∀ j ≥ N, ∀ u : ℝ, |u| ≤ ρ →
    ∀ i, |argument q j u i| ≤ ρ := by
  have lim : ∀ᶠ j : ℕ in atTop, ∀ i, q i ^ j < ρ := eventually_all.mpr fun i =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (hq i).1.le (hq i).2).eventually (gt_mem_nhds hρ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp lim
  refine ⟨N,fun j hj u hu i => ?_⟩
  cases i with
  | none => exact hu
  | some i => simpa [argument,abs_of_pos (pow_pos (hq i).1 j)] using (hN j hj i).le

theorem local_products {F : (Option I → ℝ) → ℝ} (hf : AnalyticAt ℝ F 0)
    (hq : ∀ i, q i ∈ Set.Ioo (0:ℝ) 1) :
    ∃ (ρ : ℝ) (N : ℕ) (c : ℝ × ℕ → ℝ), 0 < ρ ∧ Summable c ∧
      (∀ i, c i ≠ 0 → i.1 ∈ Set.range (spectralRate q)) ∧
      ∀ j ≥ N, ∀ u : ℝ, |u| ≤ ρ →
        HasSum (fun i => c i * (i.1^(j-N) * (ρ⁻¹*u)^i.2)) (F (argument q j u)) := by
  classical
  obtain ⟨p,r,h⟩ := hf
  obtain ⟨ρ,hρ,inball,total⟩ := inner_radius h
  obtain ⟨N,hN⟩ := argument_small hq hρ
  let a := termAt p (argument q N ρ)
  let c := clustered a (rateLabel q)
  have sc : Summable c := clustered_sum
    (summable_terms p hρ (hN N le_rfl ρ (abs_of_pos hρ).le) total) _
  have inc (i) (hi : c i ≠ 0) : i.1 ∈ Set.range (spectralRate q) := by
    obtain ⟨w,rfl⟩ := clustered_support a (rateLabel q) hi
    exact ⟨_,rfl⟩
  refine ⟨ρ,N,c,hρ,sc,inc,?_⟩
  intro j hj u hu
  let f := fun i : ℝ × ℕ => i.1^(j-N) * (ρ⁻¹*u)^i.2
  have sm := summable_terms p hρ (hN j hj u hu) total
  have st : Summable (fun w => a w * f (rateLabel q w)) :=
    sm.congr (rescale_terms p q N j hj u ρ hρ)
  have sum := sum_terms h (inball _ (hN j hj u hu)) sm
  rw [tsum_congr (rescale_terms p q N j hj u ρ hρ),clustered_eval _ f st] at sum
  rw [← sum]
  refine Summable.hasSum (sc.norm.of_norm_bounded ?_)
  intro i
  by_cases hi : c i = 0
  · simp [hi]
  obtain ⟨m,hx⟩ := inc i hi
  have b := rate_bounds hq m
  rw [hx] at b
  have hu' : |ρ⁻¹*u| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hρ),inv_mul_le_iff₀ hρ,mul_one]
    exact hu
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)

  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos b.1 _),abs_pow]
  exact (mul_le_of_le_one_right (pow_pos b.1 (j-N)).le (pow_le_one₀ (abs_nonneg _) hu')).trans
    (pow_le_one₀ b.1.le b.2)

end SpectralPairs



