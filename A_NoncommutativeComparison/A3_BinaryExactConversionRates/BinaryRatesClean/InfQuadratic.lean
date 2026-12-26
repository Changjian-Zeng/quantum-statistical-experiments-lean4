import SphereData

noncomputable section
namespace CircleLimits
open Matrix QCert Filter Topology
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] {I : Type*} [Nonempty I]

theorem inf_change {f g : I → ℝ} {d : ℝ} (hf : BddBelow (Set.range f))
    (hg : BddBelow (Set.range g)) (h : ∀ i, |f i - g i| ≤ d) :
    |sInf (Set.range f) - sInf (Set.range g)| ≤ d := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_comm]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    exact (sub_le_sub_right (csInf_le hf (Set.mem_range_self i)) d).trans
      (sub_le_comm.mp (abs_sub_le_iff.mp (h i)).1)
  · rw [sub_le_comm]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    exact (sub_le_sub_right (csInf_le hg (Set.mem_range_self i)) d).trans
      (sub_le_comm.mp (abs_sub_le_iff.mp (h i)).2)

theorem quad_delta {M : Sq D} {K : ℝ} (h : ∀ a b, ‖M a b‖ ≤ K) (x y : D → ℂ) :
    |quad M x - quad M y| ≤
      ∑ a, ∑ b, ‖star (x a) * x b - star (y a) * y b‖ * K := by
  rw [quad, quad, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [show star (x a) * (M a b * x b) - star (y a) * (M a b * y b) =
      (star (x a) * x b - star (y a) * y b) * M a b by ring, norm_mul]
  exact mul_le_mul_of_nonneg_left (h a b) (norm_nonneg _)

theorem inf_quadratic {M : I → Sq D} {K : ℝ} (_p : 0 < K)
    (h : ∀ i a b, ‖M i a b‖ ≤ K) :
    Continuous (fun z : D → ℂ => sInf (Set.range (fun i => quad (M i) z))) := by
  have bound (z : D → ℂ) : BddBelow (Set.range (fun i => quad (M i) z)) := by
    refine ⟨-(∑ a, ∑ b, ‖star (z a) * z b‖ * K), ?_⟩
    rintro _ ⟨i, rfl⟩
    simpa [quad] using (abs_le.mp (quad_delta (h i) z 0)).1
  apply continuous_iff_continuousAt.mpr
  intro y
  let d := fun x : D → ℂ => ∑ a, ∑ b, ‖star (x a) * x b - star (y a) * y b‖ * K
  have cd : Continuous d := by unfold d; fun_prop
  have z : Tendsto d (𝓝 y) (𝓝 0) := by
    have t : Tendsto d (𝓝 y) (𝓝 (d y)) := cd.continuousAt
    simpa [d] using t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) z
  rw [Real.norm_eq_abs]
  exact inf_change (bound x) (bound y) (fun i => quad_delta (h i) x y)

end CircleLimits

#print axioms CircleLimits.inf_change
#print axioms CircleLimits.quad_delta
#print axioms CircleLimits.inf_quadratic
