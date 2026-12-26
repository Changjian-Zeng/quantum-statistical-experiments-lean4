import ContactEntropy

noncomputable section
namespace AngleContact
open Real

variable {c s r : ℝ}

theorem phase_derivatives (h : Interior c s r) (y : ℝ) :
    HasDerivAt (phase c s (X r) y) (B c s r * (Y c s r-y)) (log r) ∧
    HasDerivAt (deriv (phase c s (X r) y)) ((P c s r+Q c s r) * (Y c s r-y)) (log r) ∧
    HasDerivAt (deriv (deriv (phase c s (X r) y)))
      (-2*q c s r + cubic c s r * (Y c s r-y)) (log r) := by
  have e : Interior c s (exp (log r)) := by rwa [exp_log h.radius]
  have a := phase_first e (X r) y
  have b := phase_second e (X r) y
  have d := phase_third e (X r) y
  rw [exp_log h.radius,tangent h] at a
  rw [exp_log h.radius,curvature h] at b
  rw [exp_log h.radius,third_exact h] at d
  exact ⟨a,b,d⟩

theorem normalized_derivatives (h : Interior c s r) (y : ℝ) :
    normalized c s (X r) y (log r) = -relative y (Y c s r) / 2 ∧
    HasDerivAt (normalized c s (X r) y) (B c s r * (Y c s r-y)) (log r) ∧
    HasDerivAt (deriv (normalized c s (X r) y)) ((P c s r+Q c s r) * (Y c s r-y)) (log r) ∧
    HasDerivAt (deriv (deriv (normalized c s (X r) y)))
      (-2*q c s r + cubic c s r * (Y c s r-y)) (log r) := by
  have e : Interior c s (exp (log r)) := by rwa [exp_log h.radius]
  have a := normalized_first e (X r) y
  have b := normalized_second e (X r) y
  have d := normalized_third e (X r) y
  rw [exp_log h.radius,tangent h] at a
  rw [exp_log h.radius,curvature h] at b
  rw [exp_log h.radius,third_exact h] at d
  exact ⟨normalized_value h y,a,b,d⟩

theorem at_contact (h : Interior c s r) :
    boundary c s (X r) = Y c s r ∧ HasDerivAt (boundary c s) (-1/B c s r) (X r) ∧
    normalized c s (X r) (Y c s r) (log r) = 0 ∧
    HasDerivAt (normalized c s (X r) (Y c s r)) 0 (log r) ∧
    HasDerivAt (deriv (normalized c s (X r) (Y c s r))) 0 (log r) ∧
    HasDerivAt (deriv (deriv (normalized c s (X r) (Y c s r)))) (-2*q c s r) (log r) ∧
    -2*q c s r < 0 := by
  obtain ⟨a,b,d,e⟩ := normalized_derivatives h (Y c s r)
  simp only [sub_self,mul_zero,add_zero,relative_self (Y_range h),neg_zero,zero_div] at a b d e
  exact ⟨boundary_X h,boundary_deriv h,a,b,d,e,mul_neg_of_neg_of_pos (by norm_num) (q_pos h)⟩

end AngleContact