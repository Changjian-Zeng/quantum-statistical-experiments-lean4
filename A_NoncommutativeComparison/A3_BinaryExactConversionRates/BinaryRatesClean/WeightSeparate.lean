import VectorConclusion

noncomputable section
namespace TargetForms
set_option maxHeartbeats 700000

variable {I : Type} [Fintype I]

theorem weight_of_separator (A : Set (I → ℝ)) (z : (0 : I → ℝ) ∈ A)
    (f : (I → ℝ) →L[ℝ] ℝ) (u : ℝ)
    (below : ∀ x : I → ℝ, (∀ i, x i < 0) → f x < u)
    (above : ∀ x ∈ A, u ≤ f x) :
    ∃ l : I → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i) = 1 ∧
      ∀ x ∈ A, 0 ≤ ∑ i, l i * x i := by
  classical
  have hz : u ≤ 0 := (above _ z).trans_eq (map_zero f)
  have hp : 0 < f 1 := by
    have k := (below (-1) (fun i => by simp)).trans_le hz
    rwa [map_neg, neg_lt_zero] at k
  have nn (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ f x := by
    by_contra! neg
    have k := (below ((f x / f 1) • (1 : I → ℝ) - x) (fun i => by
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact sub_neg.mpr ((div_neg_of_neg_of_pos neg hp).trans_le (hx i)))).trans_le hz
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne', sub_self] at k
    exact (lt_irrefl _ k)
  have positive (x : I → ℝ) (hx : x ∈ A) : 0 ≤ f x := by
    by_contra! neg
    have k := (below ((f x / f 1) • (1 : I → ℝ)) (fun i => by
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact div_neg_of_neg_of_pos neg hp)).trans_le (above _ hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at k
    exact (lt_irrefl _ k)
  let e : I → I → ℝ := fun i => Pi.single i 1
  let l := fun i => f (e i) / f 1
  have read (x : I → ℝ) : (∑ i, l i * x i) = f x / f 1 := by
    have eq : (∑ i, x i • e i) = x := by
      funext j
      simp [e, Finset.sum_apply, Pi.single_apply, mul_ite]
    have k := congrArg f eq
    rw [← k, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    unfold l
    rw [div_mul_eq_mul_div, mul_comm]
  refine ⟨l, fun i => div_nonneg (nn (e i) ?_) hp.le, ?_, fun x hx => ?_⟩
  · intro j
    simp only [e, Pi.single_apply]
    split <;> simp
  · simpa only [Pi.one_apply, mul_one, div_self hp.ne'] using read 1
  · rw [read]
    exact div_nonneg (positive x hx) hp.le

theorem weight_separate [Nonempty I] (A : Set (I → ℝ)) (h : Convex ℝ A)
    (z : (0 : I → ℝ) ∈ A) (p : ∀ x ∈ A, ∃ i, 0 ≤ x i) :
    ∃ l : I → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i) = 1 ∧
      ∀ x ∈ A, 0 ≤ ∑ i, l i * x i := by
  let N : Set (I → ℝ) := {x | ∀ i, x i < 0}
  have op : IsOpen N := by
    have e : N = ⋂ i : I, {x : I → ℝ | x i < 0} := by ext; simp [N]
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have cv : Convex ℝ N := by
    intro x hx y hy a b ha hb hab i
    change a * x i + b * y i < 0
    rcases ha.eq_or_lt with rfl | pos
    · rw [zero_add] at hab
      rw [zero_mul, zero_add, hab, one_mul]
      exact hy i
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg pos (hx i))
        (mul_nonpos_of_nonneg_of_nonpos hb (hy i).le)
  have dis : Disjoint N A := Set.disjoint_left.mpr fun x hx ha => by
    obtain ⟨i, hi⟩ := p x ha
    exact (hx i).not_ge hi
  obtain ⟨f, u, below, above⟩ := geometric_hahn_banach_open cv op h dis
  exact weight_of_separator A z f u below above

end TargetForms

#print axioms TargetForms.weight_of_separator
#print axioms TargetForms.weight_separate
