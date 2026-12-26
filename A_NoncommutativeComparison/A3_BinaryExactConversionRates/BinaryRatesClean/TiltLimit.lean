import Roots
import Cases

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
open Filter Real Matrix
open scoped Topology ComplexOrder
namespace QCert

variable {x y h : ℝ}

def radius (x t : ℝ) := (x ^ ((1-t)/(2*t)))^2

theorem radius_one (x : ℝ) : radius x 1 = 1 := by simp [radius]

theorem radius_slope (hx : 0 < x) : HasDerivAt (radius x) (-log x) 1 := by
  have hi := hasDerivAt_id' (1:ℝ)
  have hp : HasDerivAt (fun t : ℝ => (1-t)/(2*t)) (-1/2) 1 := by
    convert (hi.const_sub 1).fun_div (hi.const_mul 2) (by norm_num) using 1
    norm_num
  have hq := (hp.const_rpow hx).pow 2
  convert hq using 1
  · rfl
  · norm_num
    ring

theorem tilt_spectral_trace (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ h) (hu : h ≤ 1)
    (t : ℝ) :
    (sandMat (tilt x y h) (two x y) t).trace.re =
      radius x t*((1-h)*x+h*y) + radius y t*((1-h)*y+h*x) := by
  rw [diag_sand hx hy,tilt00 hh hu,tilt11 hh hu]
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow]
  simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.mul_im,Complex.add_im,
    Complex.sub_im,Complex.ofReal_im,Complex.ofReal_re,Complex.one_im,Complex.one_re]
  unfold radius
  ring

theorem tilt_spectral_det (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ h) (hu : h ≤ 1)
    (t : ℝ) :
    (sandMat (tilt x y h) (two x y) t).det.re = radius x t*radius y t*(x*y) := by
  rw [sandMat,det_mul,det_mul,tilt_det hh hu,two_mpow hx hy]
  have e (u v : ℝ) : (two u v).det = ((u*v:ℝ):ℂ) := by
    simp [two,realDiag]
  rw [e,e]
  simp only [← Complex.ofReal_mul,Complex.ofReal_re,radius]
  ring

def tiltKL (x y h : ℝ) := h*(x-y)*(log x-log y)

theorem tilt_slope (hy : 0 < y) (hxy : y ≤ x) (hh : 0 ≤ h) (hu : h ≤ 1) :
    HasDerivAt (fun t => (sandTrace (tilt x y h) (two x y) t).re) (tiltKL x y h) 1 := by
  have hx := hy.trans_le hxy
  have dx := radius_slope hx
  have dy := radius_slope hy
  let A (t : ℝ) := sandMat (tilt x y h) (two x y) t
  have ha (t : ℝ) : (A t).PosDef := sandMat_posDef (rot_pos hh hu (two_pos hx hy))
    (two_pos hx hy) t
  have hs : (A 1).trace.re = x+y := by
    unfold A
    rw [tilt_spectral_trace hx hy hh hu,radius_one,radius_one]
    ring
  have hd : (A 1).det.re = x*y := by
    unfold A
    rw [tilt_spectral_det hx hy hh hu,radius_one,radius_one,one_mul,one_mul]
  have ht : HasDerivAt (fun t => (A t).trace.re)
      (-log x*((1-h)*x+h*y) + -log y*((1-h)*y+h*x)) 1 := by
    refine ((dx.mul_const ((1-h)*x+h*y)).add (dy.mul_const ((1-h)*y+h*x))).congr_of_eventuallyEq ?_
    exact Eventually.of_forall (tilt_spectral_trace hx hy hh hu)
  have hc : ContinuousAt (fun t => (A t).det.re) 1 := by
    unfold A
    simp_rw [tilt_spectral_det hx hy hh hu]
    exact (dx.continuousAt.mul dy.continuousAt).mul continuousAt_const
  convert power_trace_slope A ha hy hxy hs hd ht hc using 1
  · rfl
  · unfold tiltKL
    ring

end QCert
#print axioms QCert.radius
#print axioms QCert.radius_one
#print axioms QCert.radius_slope
#print axioms QCert.tilt_spectral_trace
#print axioms QCert.tilt_spectral_det
#print axioms QCert.tiltKL
#print axioms QCert.tilt_slope
