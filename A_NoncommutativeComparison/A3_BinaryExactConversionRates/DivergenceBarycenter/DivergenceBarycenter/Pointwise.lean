import DivergenceBarycenter.Variance

noncomputable section
open Set Filter Topology MeasureTheory
namespace DivergenceBarycenter

variable {X : Type*} {K : Set (X → ℝ)} [MeasurableSpace K]
    {μ : Measure K} [IsProbabilityMeasure μ] {D : X → ℝ}

theorem simultaneous (hc : IsCompact K) (h : ∀ x, ∀ᵐ k ∂μ, k.val x = D x) : D ∈ K := by
  let C (x : X) := {f : X → ℝ | f x = D x}
  obtain ⟨f,hf,he⟩ := hc.inter_iInter_nonempty C
    (fun x => isClosed_eq (continuous_apply x) continuous_const) (by
      intro u
      obtain ⟨k,hk⟩ := (ae_all_iff.mpr (fun i : u => h i.val)).exists
      exact ⟨k.val,k.property,mem_iInter₂.mpr fun i hi => hk ⟨i,hi⟩⟩)
  have e : f = D := funext fun x => mem_iInter.mp he x
  exact e ▸ hf

theorem pointwise_hull {A : Set (X → ℝ)} (ha : ∀ᵐ k ∂μ, k.val ∈ A)
    (h : ∀ x, Mean μ (fun k => k.val x) (D x)) :
    D ∈ closure (convexHull ℝ A) := by
  apply mem_closure_iff.mpr
  intro U ho hu
  have hn := ho.mem_nhds hu
  rw [nhds_pi] at hn
  obtain ⟨I,t,ht,sub⟩ := Filter.mem_pi'.mp hn
  let R : (X → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun f i => f i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let F (k : K) := R k.val
  have hi (i : I) : Integrable (fun k => F k i) μ := (h i.val).1
  have e : (∫ k, F k ∂μ) = R D := by
    funext i
    rw [eval_integral hi]
    exact (h i.val).2
  have b : R D ∈ closure (R '' convexHull ℝ A) := by
    rw [← e]
    apply ((convex_convexHull ℝ A).linear_image R).closure.integral_mem
      isClosed_closure _ (integrable_pi_iff.mpr hi)
    filter_upwards [ha] with k hk
    exact subset_closure (mem_image_of_mem R (subset_convexHull ℝ A hk))
  have nb : Set.pi univ (fun i : I => t i.val) ∈ 𝓝 (R D) := by
    rw [nhds_pi]
    exact Filter.mem_pi.mpr ⟨univ,finite_univ,_,fun i => ht i.val,Subset.rfl⟩
  obtain ⟨_,⟨f,hf,rfl⟩,hf'⟩ := mem_closure_iff_frequently.mp b |>.and_eventually
    (eventually_mem_set.mpr nb) |>.exists
  exact ⟨f,sub (fun i hi => hf' ⟨i,hi⟩ (mem_univ _)),hf⟩

end DivergenceBarycenter
