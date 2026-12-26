import ArcOrbit

noncomputable section
namespace AngleLocal
open AngleCircle AngleEntropy BinomialRatio Real MeasureTheory

variable {c s r a h i j : ℝ}

theorem odd_part (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (gap : c*r < s)
    (ha : 0 ≤ a) (small : a < π/2) (h i j : ℝ) :
    (∫ t in -a..a, (density c s r h i j t).im) = 0 := by
  let f := fun t => (density c s r h i j t).im
  have odd : (∫ t in -a..a, f (-t)) = ∫ t in -a..a, -f t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    unfold f
    rw [density_neg hc hs hr gap ((arc_angle ha ht).trans_lt small),Complex.conj_im]
  rw [intervalIntegral.integral_comp_neg,neg_neg,intervalIntegral.integral_neg] at odd
  change (∫ t in -a..a, f t) = 0
  linarith only [odd]

theorem integral_real (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (gap : c*r < s)
    (ha : 0 ≤ a) (small : a < π/2) (h i j : ℝ) :
    (∫ t in -a..a, density c s r h i j t) =
      ((∫ t in -a..a, (density c s r h i j t).re : ℝ):ℂ) := by
  have ok : IntervalIntegrable (density c s r h i j) volume (-a) a :=
    (continuous_density hc hs hr gap ha small h i j).intervalIntegrable
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact (Complex.reCLM.intervalIntegral_comp_comm ok).symm
  · rw [Complex.ofReal_im,← odd_part hc hs hr gap ha small h i j]
    exact (Complex.imCLM.intervalIntegral_comp_comm ok).symm

def model (c s r h i j a : ℝ) :=
  Real.exp (logModel h i j) * localArc c s r h i j a

theorem model_integer (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (gap : c*r < s)
    (ha : 0 ≤ a) (small : a < π/2) (i : ℕ) {h j : ℕ} (hj : j ≤ h) :
    model c s r h i j a = Real.exp (logModel h i j) / r^i * arc c s r h i j a := by
  rw [model,local_integer hc hs hr gap ha small i hj,div_eq_mul_inv,mul_assoc]

def fullPhase (c s r h i j t : ℝ) : ℂ :=
  ((h*(entropy (j/h)-entropy (i/h))/2:ℝ):ℂ) + phase c s r h i j t

theorem model_integral (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (gap : c*r < s)
    (ha : 0 ≤ a) (small : a < π/2) (hh : 0 < h)
    (li : 0 < i) (hi : i < h) (lj : 0 < j) (hj : j < h) :
    (model c s r h i j a : ℂ) =
      ((amplitude h (i/h) (j/h)/(2*π) : ℝ):ℂ) *
        ∫ t in -a..a, Complex.exp (fullPhase c s r h i j t) := by
  have den (t : ℝ) : Complex.exp (phase c s r h i j t) = density c s r h i j t := rfl
  simp_rw [fullPhase,Complex.exp_add,← Complex.ofReal_exp,den]
  rw [intervalIntegral.integral_const_mul, integral_real hc hs hr gap ha small,
    model,localArc,model_exp hh li hi lj hj]
  push_cast
  ring

end AngleLocal