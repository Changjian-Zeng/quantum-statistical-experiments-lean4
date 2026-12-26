import AngleSmooth
import AngleContact

noncomputable section
namespace AngleJets
open AngleContact AngleCircle AngleLocal Real
open Complex (I)

def leftRate (c s r t : ℝ) := (s:ℂ) * position r t / leftArg c s r t
def rightRate (c s r t : ℝ) := (c:ℂ) * position r t / rightArg c s r t
def leftBend (c s r t : ℝ) := leftRate c s r t * (1-leftRate c s r t)
def rightBend (c s r t : ℝ) := rightRate c s r t * (1+rightRate c s r t)

variable {c s r t : ℝ}

theorem angular_unit (t : ℝ) :
    HasDerivAt (fun u : ℝ => (u:ℂ)*I) I t := by
  simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const I)

theorem position_deriv (r t : ℝ) :
    HasDerivAt (position r) (position r t * I) t := by
  simpa only [position,mul_assoc] using! (angular_unit t).cexp.const_mul (r:ℂ)

theorem left_log (h : Interior c s r) (ht : |t| < π/2) :
    HasDerivAt (fun u => Complex.log (leftArg c s r u)) (I * leftRate c s r t) t := by
  have p := (branch h.left h.right h.radius h.inside ht).1
  have d := ((position_deriv r t).const_mul (s:ℂ)).const_add (c:ℂ)
  convert! d.clog_real p using 1
  unfold leftRate leftArg
  ring

theorem right_log (h : Interior c s r) (ht : |t| < π/2) :
    HasDerivAt (fun u => Complex.log (rightArg c s r u)) (-I * rightRate c s r t) t := by
  have p := (branch h.left h.right h.radius h.inside ht).2
  have d := ((position_deriv r t).const_mul (c:ℂ)).const_sub (s:ℂ)
  convert! d.clog_real p using 1
  unfold rightRate rightArg
  ring

theorem left_rate (h : Interior c s r) (ht : |t| < π/2) :
    HasDerivAt (leftRate c s r) (I * leftBend c s r t) t := by
  have p := Complex.slitPlane_ne_zero (branch h.left h.right h.radius h.inside ht).1
  have d := (position_deriv r t).const_mul (s:ℂ)
  convert! d.fun_div (d.const_add (c:ℂ)) p using 1
  unfold leftBend leftRate
  unfold leftArg at p ⊢
  field_simp

theorem right_rate (h : Interior c s r) (ht : |t| < π/2) :
    HasDerivAt (rightRate c s r) (I * rightBend c s r t) t := by
  have p := Complex.slitPlane_ne_zero (branch h.left h.right h.radius h.inside ht).2
  have d := (position_deriv r t).const_mul (c:ℂ)
  convert! d.fun_div (d.const_sub (s:ℂ)) p using 1
  unfold rightBend rightRate
  unfold rightArg at p ⊢
  field_simp
  ring

theorem left_bend (h : Interior c s r) (ht : |t| < π/2) :
    HasDerivAt (leftBend c s r) (I * leftBend c s r t * (1-2*leftRate c s r t)) t := by
  have d := left_rate h ht
  convert! d.mul (d.const_sub 1) using 1
  ring

theorem right_bend (h : Interior c s r) (ht : |t| < π/2) :
    HasDerivAt (rightBend c s r) (I * rightBend c s r t * (1+2*rightRate c s r t)) t := by
  have d := right_rate h ht
  convert! d.mul (d.const_add 1) using 1
  ring

end AngleJets