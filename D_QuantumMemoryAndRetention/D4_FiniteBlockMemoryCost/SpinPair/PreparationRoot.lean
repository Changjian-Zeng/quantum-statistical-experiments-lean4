import PreparationTrace

noncomputable section
namespace GramPreparation
open InnerProductSpace Module
open scoped InnerProductSpace ComplexOrder

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {T : E →L[ℂ] E}

theorem root_columns (ht : 0 ≤ T) :
    ∃ u : Fin (finrank ℂ E) → E, ∑ i, rankOne ℂ (u i) (u i) = T := by
  let U := CFC.sqrt T
  let e := stdOrthonormalBasis ℂ E
  have pos : 0 ≤ U := CFC.sqrt_nonneg T
  have sym := (ContinuousLinearMap.nonneg_iff_isPositive.mp pos).isSymmetric
  have sq : U * U = T := CFC.sqrt_mul_sqrt_self T ht
  refine ⟨fun i => U (e i),?_⟩
  ext x
  rw [sum_apply]
  calc
    _ = U (∑ i, ⟪e i,U x⟫_ℂ • e i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : ⟪U (e i),x⟫_ℂ = ⟪e i,U x⟫_ℂ := sym _ _
      rw [rankOne_apply,h,map_smul]
    _ = U (U x) := by rw [e.sum_repr']
    _ = T x := by
      change (U * U) x = _
      rw [sq]

theorem unit_columns (ht : 0 ≤ T) (h : outputTrace T = 1) :
    ∃ u : Fin (finrank ℂ E) → E, (∑ i, ‖u i‖^2 = 1) ∧
      ∑ i, rankOne ℂ (u i) (u i) = T := by
  obtain ⟨u,e⟩ := root_columns ht
  refine ⟨u,?_,e⟩
  apply Complex.ofReal_injective
  rw [← output_trace_sum,e,Complex.ofReal_one,h]

theorem zero_output (ht : 0 ≤ T) (h : outputTrace T = 0) : T = 0 := by
  obtain ⟨u,e⟩ := root_columns ht
  have m : ∑ i, ‖u i‖ ^ 2 = 0 := by
    apply Complex.ofReal_injective
    rw [← output_trace_sum,e,Complex.ofReal_zero,h]
  have z (i) : u i = 0 := by
    have p := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖u j‖)).mp m
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (p i (Finset.mem_univ i)))
  rw [← e]
  simp [z]

end GramPreparation
