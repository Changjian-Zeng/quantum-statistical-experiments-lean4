import ArcBranch

noncomputable section
namespace AngleLocal
open AngleCircle Real MeasureTheory
open Complex (I)

variable {c s r t a : ℝ}

theorem radial_wave (hr : 0 < r) (i : ℕ) (t : ℝ) :
    Complex.exp (-((i:ℂ) * ((Real.log r:ℂ) + (t:ℂ)*I))) =
      ((r:ℂ)^i)⁻¹ * wave (-(i:ℤ)) t := by
  unfold wave
  rw [show -((i:ℂ) * ((Real.log r:ℂ) + (t:ℂ)*I)) =
      -((i:ℂ) * (Real.log r:ℂ)) + ((-(i:ℤ):ℤ):ℂ)*I*t by push_cast; ring,
    Complex.exp_add,Complex.exp_neg,Complex.exp_nat_mul,← Complex.ofReal_exp,Real.exp_log hr]

theorem integer_density (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (gap : c*r < s)
    (ht : |t| < π/2) (i : ℕ) {h j : ℕ} (hj : j ≤ h) :
    density c s r h i j t = ((r:ℂ)^i)⁻¹ * orbit c s r h i j t := by
  obtain ⟨p,q⟩ := branch hc hs hr gap ht
  rw [density,phase,← Nat.cast_sub hj,Complex.ofReal_natCast,Complex.ofReal_natCast,
    Complex.ofReal_natCast,sub_eq_add_neg,Complex.exp_add,Complex.exp_add,
    Complex.exp_nat_mul,Complex.exp_nat_mul,Complex.exp_log (Complex.slitPlane_ne_zero p),
    Complex.exp_log (Complex.slitPlane_ne_zero q),radial_wave hr]
  unfold leftArg rightArg orbit
  ring

theorem integer_real (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (gap : c*r < s)
    (ht : |t| < π/2) (i : ℕ) {h j : ℕ} (hj : j ≤ h) :
    (density c s r h i j t).re = (r^i)⁻¹ * (orbit c s r h i j t).re := by
  rw [integer_density hc hs hr gap ht i hj,← Complex.ofReal_pow,← Complex.ofReal_inv]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

def localArc (c s r h i j a : ℝ) :=
  (2*π)⁻¹ * ∫ t in -a..a, (density c s r h i j t).re

theorem local_integer (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (gap : c*r < s)
    (ha : 0 ≤ a) (small : a < π/2) (i : ℕ) {h j : ℕ} (hj : j ≤ h) :
    localArc c s r h i j a = (r^i)⁻¹ * arc c s r h i j a := by
  unfold localArc arc
  rw [mul_left_comm (r^i)⁻¹,← intervalIntegral.integral_const_mul (r^i)⁻¹]
  congr 1
  exact intervalIntegral.integral_congr fun _ ht =>
    integer_real hc hs hr gap ((arc_angle ha ht).trans_lt small) i hj

end AngleLocal