import LatticeReturn.LocalScale
import LatticeReturn.LocalCentral

noncomputable section
namespace LatticeReturn
open Real Filter Set Topology MeasureTheory

def normalKernel (v x y : ℝ) :=
  osc (-x) y * Complex.exp (-((v/2:ℝ):ℂ) * (y:ℂ)^2)

theorem normal_integral {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (∫ y : ℝ, normalKernel v x y) =
      ((2*π*(exp (-(x^2)/(2*v))/√(2*π*v)) : ℝ):ℂ) := by
  have h : 0 < ((v/2:ℝ):ℂ).re := by rw [Complex.ofReal_re]; positivity
  have he : (∫ y : ℝ, normalKernel v x y) =
      ((π:ℂ)/((v/2:ℝ):ℂ))^(1/2:ℂ) *
      Complex.exp (-((-x:ℝ):ℂ)^2/(4*((v/2:ℝ):ℂ))) :=
    fourierIntegral_gaussian h ((-x:ℝ):ℂ)
  have he₁ : ((π:ℂ)/((v/2:ℝ):ℂ))^(1/2:ℂ) = ((√(π/(v/2)):ℝ):ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have he₂ : -((-x:ℝ):ℂ)^2/(4*((v/2:ℝ):ℂ)) = ((-(x^2)/(2*v):ℝ):ℂ) := by
    push_cast
    rw [neg_sq,show (4:ℂ) * ((v:ℂ)/2) = 2*v by ring]
  have he₃ : √(π/(v/2)) * √(2*π*v) = 2*π := by
    rw [← Real.sqrt_mul (by positivity),show π/(v/2)*(2*π*v) = (2*π)*(2*π) by
      field_simp,Real.sqrt_mul_self (by positivity)]
  rw [he,he₁,he₂,← Complex.ofReal_exp,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [← mul_div_assoc,eq_div_iff (by positivity)]
  linear_combination exp (-(x^2)/(2*v))*he₃

namespace Step
variable (E : Step)

theorem kernel_centered (t : ℝ) (n : ℕ) (a : ℤ) (y : ℝ) :
    E.kernel t n a (y/√(n:ℝ)) =
      osc (-(((a:ℝ) - n*E.mu t)/√(n:ℝ))) y * E.centered t (y/√(n:ℝ))^n := by
  rw [kernel,centered,mul_pow,osc_pow,← mul_assoc]
  congr 1
  unfold osc
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem scaled_limit {N : ℕ → ℕ} {t : ℕ → ℝ} {a : ℕ → ℤ} {s x : ℝ}
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop (𝓝 s))
    (ha : Tendsto (fun n => ((a n:ℝ) - N n * E.mu (t n))/√(N n:ℝ)) atTop (𝓝 x))
    (y : ℝ) :
    Tendsto (fun n => E.scaledKernel (t n) (N n) (a n) y) atTop
      (𝓝 (normalKernel (E.variance s) x y)) := by
  have hoc : Continuous (fun v => osc (-v) y) := by unfold osc; fun_prop
  have hos := (hoc.tendsto x).comp ha
  have hc := E.centered_limit hN ht y
  have hg : Tendsto (fun n => π*√(N n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop pi_pos
      (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
  apply (hos.mul hc).congr'
  filter_upwards [hg.eventually (eventually_gt_atTop |y|)] with n hn
  have hy : y ∈ Ioc (-π*√(N n:ℝ)) (π*√(N n:ℝ)) := by
    rw [neg_mul]
    exact ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
  rw [scaledKernel,indicator_of_mem hy,kernel_centered]
  rfl

theorem local_limit : E.LocalLimit := by
  intro N t a s x hN ht ha
  let c := E.damping s / 2
  have hp : 0 < c := half_pos (E.damping_pos s)
  have hnear : ∀ᶠ n in atTop, c ≤ E.damping (t n) :=
    ((E.damping_cont.tendsto s).comp ht).eventually_const_le (half_lt_self (E.damping_pos _))
  have hlarge := hN.eventually (eventually_gt_atTop 0)
  have hint : Tendsto (fun n => ∫ y : ℝ, E.scaledKernel (t n) (N n) (a n) y) atTop
      (𝓝 (∫ y : ℝ, normalKernel (E.variance s) x y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => exp (-c*y^2))
      (Eventually.of_forall fun n => E.scaled_measurable _ _ _) _
      (integrable_exp_neg_mul_sq hp) (ae_of_all _ fun y => E.scaled_limit hN ht ha y)
    filter_upwards [hnear,hlarge] with n hn hN'
    exact ae_of_all _ fun y => E.scaled_bound _ hN' _ y hn
  rw [normal_integral (E.variance_pos s)] at hint
  have hre := (Complex.continuous_re.tendsto _).comp hint
  rw [Complex.ofReal_re] at hre
  have hp' : 2*π ≠ 0 := by positivity
  have hdiv := hre.div_const (2*π)
  rw [mul_div_cancel_left₀ _ hp'] at hdiv
  apply hdiv.congr'
  filter_upwards [hlarge] with n hn
  dsimp only [Function.comp_apply]
  rw [E.scaled_integral _ hn,Complex.ofReal_re,mul_div_cancel_left₀ _ hp']

end Step
end LatticeReturn
