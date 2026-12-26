import AngularDifferentials

noncomputable section
namespace AngleJets
open AngleContact AngleCircle AngleLocal Real
open Complex (I)

variable {c s r h : ℝ}

theorem left_zero (c s r : ℝ) : leftRate c s r 0 = (alpha c s r : ℂ) := by
  simp [leftRate,leftArg,position,alpha]

theorem right_zero (c s r : ℝ) : rightRate c s r 0 = (beta c s r : ℂ) := by
  simp [rightRate,rightArg,position,beta]

theorem slope_zero (c s r h x y : ℝ) :
    slope c s r h x y 0 = I * h * (d₁ c s x y r : ℂ) := by
  rw [slope,left_zero,right_zero,d₁]
  push_cast
  rfl

theorem bend_zero (c s r h y : ℝ) :
    bend c s r h y 0 = -(h:ℂ) * (d₂ c s y r : ℂ) := by
  unfold bend leftBend rightBend d₂ P Q
  rw [left_zero,right_zero,pow_two,Complex.I_mul_I,neg_one_mul]
  push_cast
  rfl

theorem turn_zero (c s r h y : ℝ) :
    turn c s r h y 0 = -I * h * (d₃ c s y r : ℂ) := by
  unfold turn leftBend rightBend d₃ P Q
  rw [left_zero,right_zero,pow_succ,pow_two,Complex.I_mul_I,neg_one_mul]
  push_cast
  rfl

theorem phase_zero (e : Interior c s r) (h x y : ℝ) :
    AngleLocal.phase c s r h (h*x) (h*y) 0 = ((h * AngleContact.phase c s x y (log r):ℝ):ℂ) := by
  have l : leftArg c s r 0 = ((c+s*r:ℝ):ℂ) := by simp [leftArg,position]
  have u : rightArg c s r 0 = ((s-c*r:ℝ):ℂ) := by simp [rightArg,position]
  rw [AngleLocal.phase,l,u,← Complex.ofReal_log e.plus.le,← Complex.ofReal_log e.minus.le,
    AngleContact.phase,exp_log e.radius]
  push_cast
  ring

theorem full_zero (e : Interior c s r) (hh : 0 < h) (x y : ℝ) :
    fullPhase c s r h (h*x) (h*y) 0 = ((h * normalized c s x y (log r):ℝ):ℂ) := by
  rw [fullPhase,phase_zero e,mul_div_cancel_left₀ y hh.ne',mul_div_cancel_left₀ x hh.ne',
    normalized]
  change (((h*(entropy y-entropy x)/2:ℝ):ℂ) + _) = _
  push_cast
  ring

theorem phase_origin (e : Interior c s r) (h x y : ℝ) :
    let f := AngleLocal.phase c s r h (h*x) (h*y)
    HasDerivAt f (I * h * (d₁ c s x y r : ℂ)) 0 ∧
    HasDerivAt (deriv f) (-(h:ℂ) * (d₂ c s y r : ℂ)) 0 ∧
    HasDerivAt (deriv (deriv f)) (-I * h * (d₃ c s y r : ℂ)) 0 := by
  have t : |(0:ℝ)| < π/2 := by rw [abs_zero]; exact Real.pi_div_two_pos
  rw [← slope_zero,← bend_zero,← turn_zero]
  exact ⟨angular_first e t h x y,angular_second e t h x y,angular_third e t h x y⟩

theorem full_origin (e : Interior c s r) (h x y : ℝ) :
    let f := fullPhase c s r h (h*x) (h*y)
    HasDerivAt f (I * h * (d₁ c s x y r : ℂ)) 0 ∧
    HasDerivAt (deriv f) (-(h:ℂ) * (d₂ c s y r : ℂ)) 0 ∧
    HasDerivAt (deriv (deriv f)) (-I * h * (d₃ c s y r : ℂ)) 0 := by
  have t : |(0:ℝ)| < π/2 := by rw [abs_zero]; exact Real.pi_div_two_pos
  rw [← slope_zero,← bend_zero,← turn_zero]
  exact ⟨full_first e t h x y,full_second e t h x y,full_third e t h x y⟩

theorem contact_origin (e : Interior c s r) (hh : 0 < h) :
    let f := fullPhase c s r h (h*X r) (h*Y c s r)
    f 0 = 0 ∧ HasDerivAt f 0 0 ∧ HasDerivAt (deriv f) 0 0 ∧
    HasDerivAt (deriv (deriv f)) (I * (2*h*q c s r)) 0 ∧ 0 < 2*h*q c s r := by
  have z := full_zero e hh (X r) (Y c s r)
  rw [(at_contact e).2.2.1,mul_zero,Complex.ofReal_zero] at z
  obtain ⟨a,b,d⟩ := full_origin e h (X r) (Y c s r)
  rw [contact_stationary e,Complex.ofReal_zero,mul_zero] at a
  rw [contact_flat e,Complex.ofReal_zero,mul_zero] at b
  rw [contact_cubic e] at d
  have eq : -I * h * ((-2 * q c s r:ℝ):ℂ) = I * (2*h*q c s r) := by push_cast; ring
  rw [eq] at d
  exact ⟨z,a,b,d,mul_pos (mul_pos two_pos hh) (q_pos e)⟩

theorem contact_coefficient (e : Interior c s r) (hh : 0 < h) :
    let f := fullPhase c s r h (h*X r) (h*Y c s r)
    deriv (deriv (deriv f)) 0 / 6 = I * (h*q c s r/3) ∧ 0 < h*q c s r/3 := by
  have d := (contact_origin e hh).2.2.2.1
  constructor
  · rw [d.deriv]
    ring
  · exact div_pos (mul_pos hh (q_pos e)) (by norm_num)

end AngleJets