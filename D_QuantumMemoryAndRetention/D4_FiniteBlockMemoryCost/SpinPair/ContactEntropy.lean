import ContactPhase

noncomputable section
namespace AngleContact
open Real

def entropy (x : ℝ) := -x*log x - (1-x)*log (1-x)
def relative (y z : ℝ) := y*log (y/z) + (1-y)*log ((1-y)/(1-z))
def normalized (c s x y l : ℝ) := phase c s x y l + (entropy y - entropy x)/2

variable {c s r : ℝ}

theorem mul_log_ratio (u : ℝ) {z : ℝ} (hz : 0 < z) :
    u*log (u/z) = u*(log u-log z) := by
  by_cases h : u = 0
  · simp [h]
  rw [log_div h hz.ne']

theorem relative_eq (y : ℝ) {z : ℝ} (hz : 0 < z ∧ z < 1) :
    relative y z = -entropy y - y*log z - (1-y)*log (1-z) := by
  rw [relative,mul_log_ratio _ hz.1,mul_log_ratio _ (sub_pos.mpr hz.2),entropy]
  ring

theorem relative_self {z : ℝ} (hz : 0 < z ∧ z < 1) : relative z z = 0 := by
  rw [relative_eq z hz,entropy]
  ring

theorem entropy_X (hr : 0 < r) : entropy (X r) = log (1+r^2) - 2 * X r * log r := by
  have xl : log (X r) = 2*log r - log (1+r^2) := by
    rw [X,log_div (pow_pos hr 2).ne' (den_pos r).ne',log_pow]
    norm_num
  have xr : log (1-X r) = -log (1+r^2) := by
    rw [X_compl,log_div one_ne_zero (den_pos r).ne',log_one,zero_sub]
  rw [entropy,xl,xr]
  ring

theorem log_Y (h : Interior c s r) : log (Y c s r) = 2*log (s-c*r) - log (1+r^2) := by
  rw [Y,log_div (pow_pos h.minus 2).ne' (den_pos r).ne',log_pow]
  norm_num

theorem log_Y_compl (h : Interior c s r) :
    log (1-Y c s r) = 2*log (c+s*r) - log (1+r^2) := by
  rw [Y_compl h,log_div (pow_pos h.plus 2).ne' (den_pos r).ne',log_pow]
  norm_num

theorem normalized_value (h : Interior c s r) (y : ℝ) :
    normalized c s (X r) y (log r) = -relative y (Y c s r) / 2 := by
  rw [normalized,phase,exp_log h.radius,relative_eq y (Y_range h),entropy_X h.radius,
    log_Y h,log_Y_compl h]
  ring

theorem normalized_first {l : ℝ} (h : Interior c s (exp l)) (x y : ℝ) :
    HasDerivAt (normalized c s x y) (d₁ c s x y (exp l)) l :=
  (phase_first h x y).add_const _

theorem normalized_second {l : ℝ} (h : Interior c s (exp l)) (x y : ℝ) :
    HasDerivAt (deriv (normalized c s x y)) (d₂ c s y (exp l)) l := by
  apply (phase_second h x y).congr_of_eventuallyEq
  filter_upwards [interior_near h] with t ht
  rw [(normalized_first ht x y).deriv,(phase_first ht x y).deriv]

theorem normalized_third {l : ℝ} (h : Interior c s (exp l)) (x y : ℝ) :
    HasDerivAt (deriv (deriv (normalized c s x y))) (d₃ c s y (exp l)) l := by
  apply (phase_third h x y).congr_of_eventuallyEq
  filter_upwards [interior_near h] with t ht
  rw [(normalized_second ht x y).deriv,(phase_second ht x y).deriv]

end AngleContact