import QuantumCommon.PhaseStirling
import QuantumCommon.PhaseRescale

noncomputable section
namespace QuantumCommon
open Real

def phaseScale (c s : ℝ) (h : ℕ) (x y : ℝ) : ℝ :=
  exp (-(h:ℝ) * phaseRate c s x y) / √((h:ℝ) * √(phaseDeficit c s x y))

private theorem phase_choose_ratio {h i j : ℕ}
    (hi₀ : 0 < i) (hi : i < h) (hj₀ : 0 < j) (hj : j < h) :
    √((h.choose j:ℝ) / (h.choose i:ℝ)) =
    √(phaseMass h j / phaseMass h i) *
      exp ((h:ℝ) * (phaseEntropy ((j:ℝ)/h) - phaseEntropy ((i:ℝ)/h))/2) := by
  have hh := hi₀.trans hi
  rw [phase_choose_exp hj₀ hj, phase_choose_exp hi₀ hi, mul_div_mul_comm,
    div_div_div_cancel_right₀ (by positivity : √(h:ℝ) ≠ 0), ← exp_sub, ← mul_sub]
  have he (z : ℝ) : exp z = (exp (z/2))^2 := by rw [← exp_nat_mul]; norm_num; ring
  rw [he, mul_comm (phaseMass h j / _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (exp_pos _).le, mul_comm]

private theorem phase_height_exp {c s r : ℝ} {h j i : ℕ} (hh : 0 < h) (hj : j ≤ h)
    (hr : 0 < r) (ha : 0 < c+s*r) (hb : 0 < s-c*r) :
    phaseHeight c s r h j / r^i =
    exp ((h:ℝ) * ((1-(j:ℝ)/h)*log (c+s*r) + ((j:ℝ)/h)*log (s-c*r) - ((i:ℝ)/h)*log r)) := by
  have he : (h:ℝ) * ((1-(j:ℝ)/h)*log (c+s*r) + ((j:ℝ)/h)*log (s-c*r) - ((i:ℝ)/h)*log r) =
      ((h-j:ℕ):ℝ) * log (c+s*r) + j * log (s-c*r) - i * log r := by
    rw [Nat.cast_sub hj]
    field_simp
  rw [he,exp_sub,exp_add,exp_nat_mul,exp_nat_mul,exp_nat_mul,exp_log ha,exp_log hb,
    exp_log hr,phaseHeight]

theorem phase_amplitude_scale {c s : ℝ} {h j i : ℕ}
    (hi₀ : 0 < i) (hi : i < h) (hj₀ : 0 < j) (hj : j < h) :
    let x := (i:ℝ)/h
    let y := (j:ℝ)/h
    let r := phaseRoot c s x y
    0 < r → 0 < c+s*r → 0 < s-c*r →
    phaseCurvature c s r h j = h * √(phaseDeficit c s x y) * phaseProfile c s x y →
    phaseAmplitude c s r h j i =
      (√(phaseMass h j / phaseMass h i) / √(phaseProfile c s x y)) * phaseScale c s h x y := by
  intro x y r hr ha hb hv
  have hh := hi₀.trans hi
  rw [phaseAmplitude, mul_div_assoc, phase_height_exp hh hj.le hr ha hb,
    phase_choose_ratio hi₀ hi hj₀ hj, mul_assoc, ← exp_add, hv,
    Real.sqrt_mul (by positivity : 0 ≤ (h:ℝ) * √(phaseDeficit c s x y))]
  have he : (h:ℝ) * (phaseEntropy y - phaseEntropy x)/2 +
      h * ((1-y)*log (c+s*r) + y*log (s-c*r) - x*log r) = -(h:ℝ) * phaseRate c s x y := by
    unfold phaseRate r
    ring
  rw [he, phaseScale]
  ring

end QuantumCommon
