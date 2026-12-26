import QuantumCommon.IndexDegreeGrid

/-! Recover a joint weight distribution from exponential samples on a box. -/
noncomputable section
namespace QuantumCommon
open scoped Classical
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] {δ : ℝ}

theorem indexSum_weight_eq_on_segment (w a : ι → ℝ) (v b : κ → ℝ) (hδ : 0 < δ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) δ,
      (∑ i, w i * Real.exp (a i * t)) = ∑ j, v j * Real.exp (b j * t))
    (x : ℝ) : (∑ i with a i = x, w i) = ∑ j with b j = x, v j := by
  have he : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∑ i, w i * Real.exp (a i * δ * t)) = ∑ j, v j * Real.exp (b j * δ * t) := by
    intro t ht
    simpa only [mul_assoc] using h (δ * t)
      ⟨mul_nonneg hδ.le ht.1, mul_le_of_le_one_right hδ.le ht.2⟩
  simpa only [mul_left_inj' hδ.ne'] using
    indexSum_weight_eq_on_Icc w (fun i => a i * δ) v (fun j => b j * δ) he (x * δ)

private theorem indexDegree_insert (u : τ) (S : Finset τ) (w : ι → ℝ)
    (a : ι → τ → ℝ) (x : τ → ℝ) :
    (∑ i with ∀ t ∈ insert u S, a i t = x t, w i) =
      ∑ i with ∀ t ∈ S, a i t = x t, if a i u = x u then w i else 0 := by
  rw [← Finset.sum_filter, Finset.filter_filter]
  simp only [Finset.forall_mem_insert, and_comm]

private theorem indexDegree_expose (u : τ) (S : Finset τ) (hu : u ∉ S)
    (w : ι → ℝ) (a : ι → τ → ℝ) (s : τ → ℝ) (r : ℝ) :
    (∑ i, w i * Real.exp (∑ t ∈ insert u S, a i t * Function.update s u r t)) =
      ∑ i, w i * Real.exp (∑ t ∈ S, a i t * s t) * Real.exp (a i u * r) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (∑ t ∈ S, a i t * Function.update s u r t) = ∑ t ∈ S, a i t * s t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Function.update_of_ne (show t ≠ u from fun h => hu (h ▸ ht))]
  rw [Finset.sum_insert hu, Function.update_self, he, add_comm, Real.exp_add, mul_assoc]

private theorem indexDegree_partial_weight (S : Finset τ) (w : ι → ℝ)
    (a : ι → τ → ℝ) (v : κ → ℝ) (b : κ → τ → ℝ) (hδ : 0 < δ)
    (h : ∀ s : τ → ℝ, (∀ t, s t ∈ Set.Icc (0:ℝ) δ) →
      (∑ i, w i * Real.exp (∑ t ∈ S, a i t * s t)) =
       ∑ j, v j * Real.exp (∑ t ∈ S, b j t * s t))
    (x : τ → ℝ) :
    (∑ i with ∀ t ∈ S, a i t = x t, w i) = ∑ j with ∀ t ∈ S, b j t = x t, v j := by
  induction S using Finset.induction_on generalizing w v with
  | empty => simpa using h (fun _ => 0) (fun _ => ⟨le_rfl, hδ.le⟩)
  | @insert u S hu ih =>
    rw [indexDegree_insert, indexDegree_insert]
    apply ih
    intro s hs
    have he : ∀ r ∈ Set.Icc (0:ℝ) δ,
        (∑ i, w i * Real.exp (∑ t ∈ S, a i t * s t) * Real.exp (a i u * r)) =
         ∑ j, v j * Real.exp (∑ t ∈ S, b j t * s t) * Real.exp (b j u * r) := by
      intro r hr
      rw [← indexDegree_expose u S hu, ← indexDegree_expose u S hu]
      apply h
      intro t
      by_cases ht : t = u
      · simpa only [ht, Function.update_self] using hr
      · rw [Function.update_of_ne ht]
        exact hs t
    simpa only [Finset.sum_filter, ite_mul, zero_mul] using
      indexSum_weight_eq_on_segment (fun i => w i * Real.exp (∑ t ∈ S, a i t * s t))
        (fun i => a i u) (fun j => v j * Real.exp (∑ t ∈ S, b j t * s t))
        (fun j => b j u) hδ he (x u)

/-- The same vector label must match in every coordinate. -/
theorem indexSum_weight_eq_on_box [Fintype τ] (w : ι → ℝ)
    (a : ι → τ → ℝ) (v : κ → ℝ) (b : κ → τ → ℝ) (hδ : 0 < δ)
    (h : ∀ s : τ → ℝ, (∀ t, s t ∈ Set.Icc (0:ℝ) δ) →
      (∑ i, w i * Real.exp (∑ t, a i t * s t)) =
       ∑ j, v j * Real.exp (∑ t, b j t * s t))
    (x : τ → ℝ) :
    (∑ i with a i = x, w i) = ∑ j with b j = x, v j := by
  simpa only [Finset.mem_univ, forall_true_left, funext_iff] using
    indexDegree_partial_weight Finset.univ w a v b hδ h x

end QuantumCommon
