import GramContinuation

noncomputable section
namespace FarCells
open InnerProductSpace
open scoped InnerProductSpace

def alpha (z : ℂ) : ℂ := (Real.sqrt ‖z‖ : ℝ)
def beta (z : ℂ) : ℂ := z / alpha z

theorem alpha_sq (z : ℂ) : ‖alpha z‖^2 = ‖z‖ := by
  rw [alpha,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (norm_nonneg _)]

theorem beta_sq (z : ℂ) : ‖beta z‖^2 = ‖z‖ := by
  rw [beta,norm_div,div_pow,alpha_sq]
  by_cases h : z = 0
  · simp [h]
  rw [pow_two,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]

theorem coefficient (z : ℂ) : star (alpha z) * beta z = z := by
  by_cases h : z = 0
  · simp [beta,h]
  have nz : alpha z ≠ 0 := by
    intro e
    have n := alpha_sq z
    rw [e,norm_zero,zero_pow (by decide)] at n
    exact (norm_ne_zero_iff.mpr h) n.symm
  have real : star (alpha z) = alpha z := by simp [alpha,RCLike.star_def]
  rw [real,beta]
  field_simp

theorem coefficient_zero : alpha 0 = 0 ∧ beta 0 = 0 := by simp [beta,alpha]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem rank_scalar (z : ℂ) (v : E) :
    rankOne ℂ (z • v) (z • v) = ((‖z‖^2 : ℝ):ℂ) • rankOne ℂ v v := by
  ext x
  change rankOne ℂ (z • v) (z • v) x = ((‖z‖^2 : ℝ):ℂ) • (rankOne ℂ v v x)
  rw [rankOne_apply,rankOne_apply,inner_smul_left,smul_smul,smul_smul,mul_right_comm,
    RCLike.conj_mul,Complex.ofReal_pow]
  rfl

end FarCells
