import LocalGroupLabels

noncomputable section
namespace GroupLocality
open Finset GroupSampling Submodule InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

variable {E I J D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I] [Fintype J] [Fintype D] {r t : ℝ}

theorem column_energy {A : D → I → E} (h : SideBound A r) (i : I) :
    ∑ a, ‖A a i‖^2 ≤ r := by
  classical
  have q := h (fun j => if j = i then 1 else 0)
  have e (j : I) : ‖(if j = i then (1:ℂ) else 0)‖^2 = if j = i then (1:ℝ) else 0 := by
    by_cases hji : j = i <;> simp [hji]
  simpa [ite_smul,e] using q

variable [FiniteDimensional ℂ E]

theorem column_test {S : Submodule ℂ E} {v : D → E}
    (support : ∀ a, v a ∈ S) (bound : ∑ a, ‖v a‖^2 ≤ r) (x : E) :
    ∑ a, ‖⟪v a,x⟫_ℂ‖^2 ≤ r * ‖S.starProjection x‖^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  have e : ⟪v a,S.starProjection x⟫_ℂ = ⟪v a,x⟫_ℂ := by
    rw [← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (support a)]
  rw [← e,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

theorem column_projection_inner {S : Submodule ℂ E} (x : E) :
    ⟪S.starProjection x,x⟫_ℂ = ((‖S.starProjection x‖^2 : ℝ) : ℂ) := by
  have h : S.starProjection x ∈ S := by
    rw [starProjection_apply]
    exact Subtype.property _
  have e := inner_starProjection_left_eq_right S (S.starProjection x) x
  rw [starProjection_eq_self_iff.mpr h] at e
  rw [e,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

omit [FiniteDimensional ℂ E] in
theorem column_rank_inner (v : D → E) (x : E) :
    ⟪(∑ a, rankOne ℂ (v a) (v a)) x,x⟫_ℂ =
      ((∑ a, ‖⟪v a,x⟫_ℂ‖^2 : ℝ) : ℂ) := by
  rw [sum_apply,sum_inner,Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [rankOne_apply,inner_smul_left,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem column_band_order {S : Submodule ℂ E} {v : D → E}
    (support : ∀ a, v a ∈ S) (bound : ∑ a, ‖v a‖^2 ≤ 1) :
    (∑ a, rankOne ℂ (v a) (v a)) ≤ S.starProjection := by
  rw [← sub_nonneg,ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_complex]
  intro x
  rw [sub_apply,inner_sub_left,column_projection_inner,
    column_rank_inner,← Complex.ofReal_sub]
  have e := column_test support bound x
  rw [one_mul] at e
  exact ⟨rfl,sub_nonneg.mpr e⟩

theorem LocalRealizes.band_order {S : I → Submodule ℂ E} {T : J → Submodule ℂ E}
    {X : I → J → ℂ} {k : ℕ} (h : LocalRealizes S T X r t k) (hr : r ≤ 1) (ht : t ≤ 1) :
    ∃ (n : ℕ) (A : Fin n → I → E) (B : Fin n → J → E),
      SideBound A r ∧ SideBound B t ∧
      (∀ i j, ∑ a, ⟪A a i,B a j⟫_ℂ = X i j) ∧ (∀ a, imageWidth (A a) (B a) ≤ k) ∧
      (∀ a i, A a i ∈ S i) ∧ (∀ a j, B a j ∈ T j) ∧
      (∀ i, (∑ a, rankOne ℂ (A a i) (A a i)) ≤ (S i).starProjection) ∧
      (∀ j, (∑ a, rankOne ℂ (B a j) (B a j)) ≤ (T j).starProjection) := by
  obtain ⟨n,A,B,l,u,e,b,s,v⟩ := h
  refine ⟨n,A,B,l,u,e,b,s,v,fun i => ?_,fun j => ?_⟩
  · exact column_band_order (fun a => s a i) ((column_energy l i).trans hr)
  exact column_band_order (fun a => v a j) ((column_energy u j).trans ht)

end GroupLocality
