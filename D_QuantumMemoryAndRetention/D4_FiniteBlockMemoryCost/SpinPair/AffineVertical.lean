import AngleMoment
import AngleAffine

noncomputable section
namespace AngleWeighted
open AngleAffine

theorem vertical_eq (k : ℕ) (Λ : ℝ) :
    AngleMoment.vertical k Λ = iteratedDeriv k AiryEquation.value Λ := by
  rw [← moment_eq,moment]
  simp_rw [kernel_eq]
  rfl

theorem power_bound (k : ℕ) (v : ℝ) : ‖(Z v)^k‖ ≤ (1+|v|)^k := by
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold Z
  apply (norm_add_le _ _).trans_eq
  simp

theorem power_measurable (k : ℕ) : Measurable (fun v => (Z v)^k) := by
  unfold Z
  fun_prop

end AngleWeighted