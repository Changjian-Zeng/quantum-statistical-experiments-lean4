import LocalProducts
noncomputable section
namespace SpectralPairs
open Filter Topology

theorem germ_separate {I : Type} [Fintype I] {q : I → ℝ}
    (hq : ∀ i, q i ∈ Set.Ioo (0:ℝ) 1)
    {F : (Option I → ℝ) → ℝ} (hf : AnalyticAt ℝ F 0)
    (hz : ∀ᶠ j : ℕ in atTop, F (argument q j (j:ℝ)⁻¹) = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j : ℕ in atTop, ∀ u : ℝ, |u| ≤ ρ → F (argument q j u) = 0 := by
  obtain ⟨ρ,N,c,p,s,inc,repr⟩ := local_products hf hq
  have pos : ∀ x ∈ Set.range (spectralRate q), 0 < x := by
    rintro _ ⟨m,rfl⟩
    exact (rate_bounds hq m).1
  have zero : ∀ i, c i = 0 := by
    apply grouped_vanish (sparse_rate hq) pos s inc N (inv_pos.mpr p)
    have lim : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    filter_upwards [hz,eventually_ge_atTop N,lim.eventually (gt_mem_nhds p)] with j z ge lt
    have h := repr j ge _ (show |(j:ℝ)⁻¹| ≤ ρ by rw [abs_of_nonneg (by positivity)]; exact lt.le)
    rw [z] at h
    simpa only [div_eq_mul_inv] using h
  refine ⟨ρ,p,?_⟩
  filter_upwards [eventually_ge_atTop N] with j ge u hu
  simpa only [zero,zero_mul,tsum_zero] using (repr j ge u hu).tsum_eq.symm

def liftArgument {I J : Type} (σ : I → J) (z : Option J → ℝ) :
    Option I → ℝ := fun i => z (i.map σ)

theorem analytic_lift {I J : Type} [Fintype I] [Fintype J] (σ : I → J)
    {F : (Option I → ℝ) → ℝ} (hf : AnalyticAt ℝ F 0) :
    AnalyticAt ℝ (fun z => F (liftArgument σ z)) 0 := by
  have h : AnalyticAt ℝ (liftArgument σ) 0 := by
    apply AnalyticAt.pi
    intro i
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option J => ℝ)
      (i.map σ)).analyticAt _
  exact (show AnalyticAt ℝ F (liftArgument σ 0) from hf).comp h

theorem argument_lift {I J : Type} (σ : I → J) (q : J → ℝ) (j : ℕ) (u : ℝ) :
    liftArgument σ (argument q j u) = argument (q ∘ σ) j u := by
  funext i
  cases i <;> rfl

theorem pair_samples {I J : Type} [Fintype I] [Fintype J] {q : I → ℝ} {r : J → ℝ}
    (hq : ∀ i, q i ∈ Set.Ioo (0:ℝ) 1) (hr : ∀ j, r j ∈ Set.Ioo (0:ℝ) 1)
    {F : (Option I → ℝ) → ℝ} {G : (Option J → ℝ) → ℝ}
    (hf : AnalyticAt ℝ F 0) (hg : AnalyticAt ℝ G 0)
    (hz : ∀ᶠ j : ℕ in atTop, F (argument q j (j:ℝ)⁻¹) = G (argument r j (j:ℝ)⁻¹)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j : ℕ in atTop, ∀ u : ℝ, |u| ≤ ρ →
      F (argument q j u) = G (argument r j u) := by
  let t := Sum.elim q r
  have ht : ∀ i, t i ∈ Set.Ioo (0:ℝ) 1 := by
    rintro (i|i)
    · exact hq i
    · exact hr i
  let L := fun z : Option (I ⊕ J) → ℝ =>
    F (liftArgument Sum.inl z) - G (liftArgument Sum.inr z)
  have h : AnalyticAt ℝ L 0 := (analytic_lift _ hf).sub (analytic_lift _ hg)
  have e (j u) : L (argument t j u) = F (argument q j u) - G (argument r j u) := by
    unfold L
    rw [argument_lift,argument_lift]
    rfl
  have z : ∀ᶠ j : ℕ in atTop, L (argument t j (j:ℝ)⁻¹) = 0 := by
    filter_upwards [hz] with j he
    rw [e,he,sub_self]
  obtain ⟨ρ,p,s⟩ := germ_separate ht h z
  refine ⟨ρ,p,?_⟩
  filter_upwards [s] with j hj u hu
  exact sub_eq_zero.mp ((e j u).symm.trans (hj u hu))

end SpectralPairs

