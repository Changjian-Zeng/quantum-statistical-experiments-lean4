import SideGramForm

noncomputable section
namespace GramRemainder
open Matrix GroupSampling
open scoped InnerProductSpace MatrixOrder ComplexOrder

variable {I D E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I] [Fintype D] [DecidableEq I] {A : D → I → E}

theorem gram_root (h : SideBound A 1) :
    (CFC.sqrt (1 - sideGram A))ᴴ * CFC.sqrt (1 - sideGram A) = 1 - sideGram A := by
  rw [(CFC.sqrt_nonneg (1 - sideGram A)).posSemidef.isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ (gram_positive h).nonneg

theorem gram_coefficients (h : SideBound A 1) :
    ∃ U : I → I → ℂ, ∀ i j,
      (∑ d, ⟪A d i,A d j⟫_ℂ) + ∑ z, star (U z i) * U z j = if i = j then 1 else 0 := by
  let U := CFC.sqrt (1 - sideGram A)
  have e : sideGram A + Uᴴ * U = 1 := by
    rw [show Uᴴ * U = 1 - sideGram A from gram_root h,add_sub_cancel]
  refine ⟨fun i j => U i j,fun i j => ?_⟩
  have t := congrArg (fun M => M i j) e
  simpa only [Matrix.add_apply,Matrix.mul_apply,conjTranspose_apply,sideGram,Matrix.of_apply,
    Matrix.one_apply] using t

omit [DecidableEq I] in
theorem gram_diagonal {U : I → I → ℂ}
    (i : I) (e : (∑ d, ⟪A d i,A d i⟫_ℂ) + ∑ z, star (U z i) * U z i = 1) :
    (∑ z, star (U z i) * U z i) = ((1 - ∑ d, ‖A d i‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_sum,eq_sub_iff_add_eq',← e]
  refine congrArg (· + ∑ z, star (U z i) * U z i) (Finset.sum_congr rfl fun d _ => ?_)
  rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
  rfl

end GramRemainder
