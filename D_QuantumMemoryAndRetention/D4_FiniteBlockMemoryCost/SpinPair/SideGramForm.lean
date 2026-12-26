import Tables

noncomputable section
namespace GramRemainder
open Matrix GroupSampling
open scoped InnerProductSpace MatrixOrder ComplexOrder

variable {I D E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I] [Fintype D]

def sideGram (A : D → I → E) : Matrix I I ℂ :=
  Matrix.of fun i j => ∑ d, ⟪A d i,A d j⟫_ℂ

omit [Fintype I] in
theorem side_hermitian (A : D → I → E) : (sideGram A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [sideGram,Matrix.of_apply,star_sum,RCLike.star_def,inner_conj_symm]

theorem side_form (A : D → I → E) (x : I → ℂ) :
    star x ⬝ᵥ (sideGram A *ᵥ x) = ((∑ d, ‖∑ i, x i • A d i‖^2 : ℝ) : ℂ) := by
  have e (d) : ((‖∑ i, x i • A d i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, star (x i) * (⟪A d i,A d j⟫_ℂ * x j) := by
    rw [Complex.ofReal_pow]
    have a : ⟪∑ i, x i • A d i,∑ i, x i • A d i⟫_ℂ = (↑‖∑ i, x i • A d i‖ : ℂ)^2 :=
      inner_self_eq_norm_sq_to_K _
    rw [← a,sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left,inner_smul_right,RCLike.star_def,mul_comm (x j)]
  rw [Complex.ofReal_sum]
  simp_rw [e]
  rw [Finset.sum_comm (s := Finset.univ (α := D))]
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,sideGram,Matrix.of_apply,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem side_identity (x : I → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,RCLike.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem gram_positive [DecidableEq I] {A : D → I → E} (h : SideBound A 1) :
    (1 - sideGram A).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub (side_hermitian A))
  intro x
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,side_identity,side_form,
    ← Complex.ofReal_sub]
  have u := h x
  rw [one_mul] at u
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr u,rfl⟩

end GramRemainder
