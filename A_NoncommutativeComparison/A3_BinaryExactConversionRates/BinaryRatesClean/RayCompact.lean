import PeakConclusion

namespace RayForms
set_option maxHeartbeats 800000

theorem compact_orders {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    {I : Type*} (U : I → Set K) (n : I → ℕ) (r : I → ℝ)
    (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 0 ≤ r i) (lt : ∀ i, r i < 1) :
    ∃ M : ℕ, 0 < M ∧ ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧
      ∀ x, ∃ i, x ∈ U i ∧ n i ∣ M ∧ r i ≤ b := by
  classical
  have cover : (Set.univ : Set K) ⊆ ⋃ i, U i := fun x _ => Set.mem_iUnion.mpr (cov x)
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U op cover
  obtain ⟨x₀⟩ := ‹Nonempty K›
  obtain ⟨i₀,hi₀,_⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x₀))
  obtain ⟨j,_,upper⟩ := Finset.exists_max_image S r ⟨i₀,hi₀⟩
  refine ⟨∏ i ∈ S, n i,Finset.prod_pos fun i _ => hn i,r j,hr j,lt j,?_⟩
  intro x
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
  exact ⟨i,hx,Finset.dvd_prod_of_mem n hi,upper i hi⟩

theorem sphere_compact (D : Type) [Fintype D] :
    IsCompact {x : D → ℂ | (∑ i, ‖x i‖^2) = 1} := by
  apply (isCompact_closedBall (0 : D → ℂ) 1).of_isClosed_subset
  · exact isClosed_eq (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).norm.pow 2) continuous_const
  intro x hx
  change (∑ i, ‖x i‖^2) = 1 at hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have h := Finset.single_le_sum (f := fun j => ‖x j‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hx] at h
  nlinarith [sq_nonneg (‖x i‖ - 1)]

theorem sphere_nonempty (D : Type) [Fintype D] [Nonempty D] :
    Set.Nonempty {x : D → ℂ | (∑ i, ‖x i‖^2) = 1} := by
  classical
  obtain ⟨j⟩ := ‹Nonempty D›
  refine ⟨fun i => if i = j then 1 else 0,?_⟩
  simp [apply_ite (norm : ℂ → ℝ),ite_pow]

end RayForms
#print axioms RayForms.compact_orders
#print axioms RayForms.sphere_compact
#print axioms RayForms.sphere_nonempty
