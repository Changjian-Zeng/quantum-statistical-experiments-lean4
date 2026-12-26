import PreparationRoot

noncomputable section
namespace GramPreparation
open InnerProductSpace Module
open scoped InnerProductSpace ComplexOrder

variable {I D E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I] [Fintype D]

theorem weighted_output (A : D → I → E) (w : I → ℝ) (Z : E →L[ℂ] E) :
    (∑ i, (w i : ℂ) • ((∑ d, rankOne ℂ (A d i) (A d i)) +
      ((1 - ∑ d, ‖A d i‖^2 : ℝ) : ℂ) • Z)) =
    columnOutput A w + (missingMass A w : ℂ) • Z := by
  simp only [smul_add,Finset.sum_add_distrib,columnOutput,missingMass,Complex.ofReal_sum,
    Finset.sum_smul,smul_smul,Complex.ofReal_mul]

variable [FiniteDimensional ℂ E] {Y T : E →L[ℂ] E} {a : ℝ}

theorem positive_preparation (ht : 0 ≤ T) (ha : 0 < a) (e : outputTrace T = (a : ℂ)) :
    ∃ v : Fin (finrank ℂ E) → E, (∑ i, ‖v i‖^2 = 1) ∧
      (a : ℂ) • ∑ i, rankOne ℂ (v i) (v i) = T := by
  obtain ⟨u,hu⟩ := root_columns ht
  let z : ℂ := ((Real.sqrt a)⁻¹ : ℝ)
  have scale : star z * z = (a : ℂ)⁻¹ := by
    unfold z
    rw [RCLike.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← sq,inv_pow,
      Real.sq_sqrt ha.le,Complex.ofReal_inv]
  let v := fun i => z • u i
  have hv : (∑ i, rankOne ℂ (v i) (v i)) = (a : ℂ)⁻¹ • T := by
    simp only [v,GramRemainder.prepared_scalar,scale,← Finset.smul_sum,hu]
  have nz : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  refine ⟨v,?_,?_⟩
  · apply Complex.ofReal_injective
    rw [← output_trace_sum,hv,map_smul,smul_eq_mul,e,inv_mul_cancel₀ nz,Complex.ofReal_one]
  rw [hv,smul_smul,mul_inv_cancel₀ nz,one_smul]

theorem normalized_preparation (hy : 0 ≤ Y) (tr : outputTrace Y = 1)
    (ht : 0 ≤ T) (ha : 0 ≤ a) (e : outputTrace T = (a : ℂ)) :
    ∃ v : Fin (finrank ℂ E) → E, (∑ i, ‖v i‖^2 = 1) ∧
      (a : ℂ) • ∑ i, rankOne ℂ (v i) (v i) = T := by
  rcases ha.eq_or_lt with h|h
  · obtain ⟨v,hv,_⟩ := unit_columns hy tr
    rw [← h,Complex.ofReal_zero] at e
    refine ⟨v,hv,?_⟩
    rw [← h,Complex.ofReal_zero,zero_smul,zero_output ht e]
  exact positive_preparation ht h e

end GramPreparation
