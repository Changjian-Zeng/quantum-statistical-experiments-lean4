import QuantumSpectral.AtomicPrior

/-! Compactness turns simultaneous finite approximations into one common prior. -/
namespace QuantumSpectral
open MeasureTheory Set

theorem measure_limit {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] (V : Set (K → ℝ))
    (hc : ∀ f ∈ V, Continuous f)
    (approx : ∀ F : Finset (K → ℝ), (∀ f ∈ F, f ∈ V) → ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, ∃ p : Fin n → K, ∃ w : Fin n → ℝ, Prior w ∧
        ∀ f ∈ F, 1-ε ≤ ∑ i, w i * f (p i)) :
    ∃ μ : ProbabilityMeasure K, ∀ f ∈ V, 1 ≤ ∫ x, f x ∂(μ : Measure K) := by
  classical
  let J := V × {ε : ℝ // 0 < ε}
  let W : J → Set (ProbabilityMeasure K) := fun j =>
    {μ | 1 - j.2.val ≤ ∫ x, j.1.val x ∂(μ : Measure K)}
  have closed (j : J) : IsClosed (W j) := by
    let g : ContinuousMap K ℝ := ⟨j.1.val, hc _ j.1.property⟩
    exact isClosed_le continuous_const (ProbabilityMeasure.continuous_integral_continuousMap g)
  have finite (s : Finset J) : (⋂ j ∈ s, W j).Nonempty := by
    have least : ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ s, δ ≤ j.2.val := by
      rcases s.eq_empty_or_nonempty with e | ne
      · exact ⟨1, one_pos, by simp [e]⟩
      obtain ⟨j,_,hj⟩ := s.exists_min_image (fun i => i.2.val) ne
      exact ⟨_, j.2.property, hj⟩
    obtain ⟨δ, hd, hl⟩ := least
    let F := s.image fun j => j.1.val
    have sub : ∀ f ∈ F, f ∈ V := by
      intro f hf
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
      exact j.1.property
    obtain ⟨n,p,w,hw,h⟩ := approx F sub δ hd
    obtain ⟨μ, hμ⟩ := discrete_measure p w hw
    refine ⟨μ, mem_iInter₂.mpr fun j hj => ?_⟩
    have mem : j.1.val ∈ F := Finset.mem_image_of_mem _ hj
    change 1 - j.2.val ≤ ∫ x, j.1.val x ∂(μ : Measure K)
    rw [hμ _ (hc _ j.1.property)]
    exact (sub_le_sub_left (hl j hj) 1).trans (h _ mem)
  obtain ⟨μ, hm⟩ := CompactSpace.iInter_nonempty closed finite
  refine ⟨μ,fun f hf => ?_⟩
  by_contra! lt
  let v := ∫ x, f x ∂(μ : Measure K)
  have low : v < 1 := lt
  have pos : 0 < (1-v)/2 := half_pos (sub_pos.mpr low)
  have bound : 1 - (1-v)/2 ≤ v := mem_iInter.mp hm (⟨f,hf⟩,⟨_,pos⟩)
  linarith only [low,bound]

end QuantumSpectral
