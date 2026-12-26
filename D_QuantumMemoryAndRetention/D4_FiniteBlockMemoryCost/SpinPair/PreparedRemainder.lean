import RemainderColumns

noncomputable section
namespace GramRemainder
open Finset Module InnerProductSpace
open scoped InnerProductSpace

variable {I D L E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def prepared (U : I → I → ℂ) (v : L → E) (q : I × L) (i : I) : E :=
  U q.1 i • v q.2

theorem prepared_rank [FiniteDimensional ℂ E] (U : I → I → ℂ) (v : L → E) (q : I × L) :
    finrank ℂ (Submodule.span ℂ (Set.range (prepared U v q))) ≤ 1 := by
  let f := fun _ : Fin 1 => v q.2
  have e : Submodule.span ℂ (Set.range (prepared U v q)) ≤ Submodule.span ℂ (Set.range f) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)
  exact (Submodule.finrank_mono e).trans ((finrank_range_le_card f).trans_eq (Fintype.card_fin 1))

theorem prepared_scalar (z : ℂ) (y : E) :
    rankOne ℂ (z • y) (z • y) = (star z * z) • rankOne ℂ y y := by
  ext x
  change (rankOne ℂ (z • y) (z • y)) x = (star z * z) • ((rankOne ℂ y y) x)
  rw [rankOne_apply,rankOne_apply,inner_smul_left,smul_smul,smul_smul,
    RCLike.star_def,mul_right_comm]

variable [Fintype I] [Fintype D] [Fintype L]

theorem prepared_inner (U : I → I → ℂ) {v : L → E} (hv : ∑ l, ‖v l‖^2 = 1) (i j : I) :
    ∑ q, ⟪prepared U v q i,prepared U v q j⟫_ℂ = ∑ z, star (U z i) * U z j := by
  have e : ∑ l, ⟪v l,v l⟫_ℂ = 1 := by
    calc
      _ = ((∑ l, ‖v l‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
        rfl
      _ = 1 := by rw [hv,Complex.ofReal_one]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  simp only [prepared,inner_smul_left,inner_smul_right,← mul_sum,e,mul_one,RCLike.star_def]
  exact mul_comm _ _

theorem prepared_output {A : D → I → E} {U : I → I → ℂ} (v : L → E)
    (i : I) (e : (∑ d, ⟪A d i,A d i⟫_ℂ) + ∑ z, star (U z i) * U z i = 1) :
    ∑ q, rankOne ℂ (prepared U v q i) (prepared U v q i) =
      ((1 - ∑ d, ‖A d i‖^2 : ℝ) : ℂ) • ∑ l, rankOne ℂ (v l) (v l) := by
  rw [Fintype.sum_prod_type,← gram_diagonal i e,sum_smul]
  simp only [prepared,prepared_scalar,smul_sum]

end GramRemainder
