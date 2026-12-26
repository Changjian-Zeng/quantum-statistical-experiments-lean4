import AngleAmplitude

noncomputable section
namespace AngleEntropy
open FactorialRemainder BinomialRatio

variable {h x y i j : ℝ}

theorem pair_main (hh : 0 < h) (lx : 0 < x) (hx : x < 1) :
    mainTerm (h*x) + mainTerm (h-h*x) =
      (h+1) * Real.log h - h - h * entropy x + Real.log (x*(1-x))/2 +
      (1/(x*(1-x)))/(12*h) := by
  have a := sub_pos.mpr hx
  have r : 1/(12*(h*x)) + 1/(12*(h*(1-x))) = (1/(x*(1-x)))/(12*h) := by
    field_simp
    ring
  rw [show h-h*x = h*(1-x) by ring,mainTerm,mainTerm,entropy,
    Real.log_mul hh.ne' lx.ne',Real.log_mul hh.ne' a.ne',
    Real.log_mul lx.ne' a.ne',← r]
  ring

theorem scaled_model (hh : 0 < h) (lx : 0 < x) (hx : x < 1) (ly : 0 < y) (hy : y < 1) :
    logModel h (h*x) (h*y) =
      h*(entropy y - entropy x)/2 + Real.log (bZero x y) + bOne x y / h := by
  rw [logModel,← sub_add_eq_sub_sub,pair_main hh lx hx,pair_main hh ly hy,
    b_zero_log lx hx ly hy,bOne]
  ring

theorem model_log (hh : 0 < h) (li : 0 < i) (hi : i < h) (lj : 0 < j) (hj : j < h) :
    logModel h i j = h*(entropy (j/h)-entropy (i/h))/2 +
      Real.log (amplitude h (i/h) (j/h)) := by
  have lx := div_pos li hh
  have ly := div_pos lj hh
  have hx := (div_lt_one hh).mpr hi
  have hy := (div_lt_one hh).mpr hj
  have e := scaled_model hh lx hx ly hy
  rw [mul_div_cancel₀ i hh.ne',mul_div_cancel₀ j hh.ne'] at e
  rw [e,amplitude_log h lx hx ly hy,add_assoc]

theorem model_exp (hh : 0 < h) (li : 0 < i) (hi : i < h) (lj : 0 < j) (hj : j < h) :
    Real.exp (logModel h i j) = amplitude h (i/h) (j/h) *
      Real.exp (h*(entropy (j/h)-entropy (i/h))/2) := by
  have p := amplitude_pos h (div_pos li hh) ((div_lt_one hh).mpr hi)
    (div_pos lj hh) ((div_lt_one hh).mpr hj)
  rw [model_log hh li hi lj hj, Real.exp_add, Real.exp_log p, mul_comm]

end AngleEntropy