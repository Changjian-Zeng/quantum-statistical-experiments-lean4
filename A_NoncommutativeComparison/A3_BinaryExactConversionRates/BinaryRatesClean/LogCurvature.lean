import SphereData

noncomputable section
namespace CircleLimits
open Filter Topology

theorem log_curvature {C C₁ C₂ : ℝ → ℝ} (β : ℝ)
    (p : ∀ t ∈ Set.Ici (0 : ℝ), 0 < C t)
    (d : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt C (C₁ t) t)
    (e : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt C₁ (C₂ t) t)
    (f : ∀ t ∈ Set.Ioi (0 : ℝ), C t * C₂ t ≤ C₁ t ^ 2) :
    ConcaveOn ℝ (Set.Ici 0) (fun t => Real.log (C t) + β*t) := by
  let F := fun t => Real.log (C t) + β*t
  have first (t : ℝ) (ht : t ∈ Set.Ici 0) : HasDerivAt F (C₁ t / C t + β) t := by
    have a := ((d t ht).log (p t ht).ne').add ((hasDerivAt_id' t).const_mul β)
    rw [mul_one] at a
    exact a
  have second (t : ℝ) (ht : t ∈ Set.Ioi 0) :
      HasDerivAt (deriv F) ((C₂ t * C t - C₁ t * C₁ t) / C t ^ 2) t := by
    have h := Set.Ioi_subset_Ici_self ht
    have q := ((e t ht).div (d t h) (p t h).ne').add_const β
    apply q.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (first s (Set.Ioi_subset_Ici_self hs)).deriv
  refine concaveOn_of_deriv2_nonpos (convex_Ici (0 : ℝ)) ?_ ?_ ?_ ?_
  · exact fun t ht => (first t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (first t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun t ht => (second t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    change deriv (deriv F) t ≤ 0
    rw [(second t ht).deriv, mul_comm (C₂ t), ← sq]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (f t ht)) (sq_nonneg _)

end CircleLimits

#print axioms CircleLimits.log_curvature
