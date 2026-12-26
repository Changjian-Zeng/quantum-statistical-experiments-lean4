import Mix

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert

variable {x y h t : ℝ}

theorem tilt_det (hh : 0 ≤ h) (hu : h ≤ 1) (x y : ℝ) :
    (tilt x y h).det = (two x y).det := by
  have e := congrArg Matrix.det (turn_sq hh hu)
  rw [det_mul,det_one] at e
  rw [tilt,turn_star,det_mul,det_mul,mul_right_comm,e,one_mul]

theorem two_det (x y : ℝ) : (two y x).det = (two x y).det := by
  rw [← tilt_one x y,tilt_det (by norm_num) (by norm_num)]

theorem det_sand {A B : Sq Bit} (he : A.det = B.det) (M : Sq Bit) (t : ℝ) :
    (sandMat A M t).det = (sandMat B M t).det := by
  simp only [sandMat,det_mul,he]

theorem tilt00 (hh : 0 ≤ h) (hu : h ≤ 1) (x y : ℝ) :
    (tilt x y h) 0 0 = (1-h:ℂ)*x + h*y := by
  have e : (Real.sqrt h : ℂ)^2 = (h:ℂ) := by exact_mod_cast Real.sq_sqrt hh
  have d : (Real.sqrt (1-h) : ℂ)^2 = 1-(h:ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hu)
  rw [tilt,turn_star,two,realDiag,Matrix.mul_apply]
  simp only [mul_diagonal,Fin.sum_univ_two]
  simp [turn]
  linear_combination (x:ℂ)*d + (y:ℂ)*e

theorem tilt11 (hh : 0 ≤ h) (hu : h ≤ 1) (x y : ℝ) :
    (tilt x y h) 1 1 = (1-h:ℂ)*y + h*x := by
  have e : (Real.sqrt h : ℂ)^2 = (h:ℂ) := by exact_mod_cast Real.sq_sqrt hh
  have d : (Real.sqrt (1-h) : ℂ)^2 = 1-(h:ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hu)
  rw [tilt,turn_star,two,realDiag,Matrix.mul_apply]
  simp only [mul_diagonal,Fin.sum_univ_two]
  simp [turn]
  linear_combination (y:ℂ)*d + (x:ℂ)*e

theorem diag_sand (hx : 0 < x) (hy : 0 < y) (M : Sq Bit) (t : ℝ) :
    (sandMat M (two x y) t).trace =
      ((x ^ ((1-t)/(2*t)) : ℝ) : ℂ) ^ 2 * M 0 0 + ((y ^ ((1-t)/(2*t)) : ℝ) : ℂ) ^ 2 * M 1 1 := by
  rw [sandMat,two_mpow hx hy,two,realDiag]
  simp only [Matrix.trace,diag_apply,Fin.sum_univ_two,mul_diagonal,diagonal_mul]
  simp
  ring

theorem trace_mix (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ h) (hu : h ≤ 1) (t : ℝ) :
    (sandMat (tilt x y h) (two x y) t).trace =
      (1-h:ℂ)*(sandMat (two x y) (two x y) t).trace +
        (h:ℂ)*(sandMat (two y x) (two x y) t).trace := by
  simp only [diag_sand hx hy,tilt00 hh hu,tilt11 hh hu]
  simp [two,realDiag]
  ring

theorem gap_sand (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    (sandMat (two y x) (two x y) t).trace.re -
    (sandMat (two x y) (two x y) t).trace.re =
      (x-y)*((y^((1-t)/(2*t)))^2-(x^((1-t)/(2*t)))^2) := by
  simp only [diag_sand hx hy]
  simp [two,realDiag,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_add]
  ring

theorem gap_tilt (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ h) (hu : h ≤ 1) (t : ℝ) :
    (sandMat (tilt x y h) (two x y) t).trace.re -
    (sandMat (two x y) (two x y) t).trace.re =
      h*(x-y)*((y^((1-t)/(2*t)))^2-(x^((1-t)/(2*t)))^2) := by
  have e := gap_sand hx hy t
  rw [trace_mix hx hy hh hu t]
  simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
  linear_combination h*e

end QCert

#print axioms QCert.tilt_det
#print axioms QCert.two_det
#print axioms QCert.det_sand
#print axioms QCert.tilt00
#print axioms QCert.tilt11
#print axioms QCert.diag_sand
#print axioms QCert.trace_mix
#print axioms QCert.gap_sand
#print axioms QCert.gap_tilt
