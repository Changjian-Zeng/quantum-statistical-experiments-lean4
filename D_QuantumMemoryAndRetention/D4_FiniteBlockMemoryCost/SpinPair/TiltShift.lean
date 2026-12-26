import TiltIntegral

noncomputable section
namespace AngleTilt
open Real AngleContact AngleCubic AngleCircle AngleLocal Set

def Z (v : ℝ) : ℂ := -1 + (v:ℂ)*Complex.I

def shiftedPhase (c s r W H x y u a t : ℝ) :=
  AngleLocal.phase c s W H (H*x-a/u) (H*y) t -
    AngleLocal.phase c s W H (H*x) (H*y) 0 - (((a/u)*log r:ℝ):ℂ)

def shift (c s r W H x y u θ a : ℝ) :=
  (2*π*u)⁻¹ * ∫ t in -θ..θ, (Complex.exp (shiftedPhase c s r W H x y u a t)).re

variable {c s W r u θ : ℝ}

theorem delta_continuous (e : Interior c s W) (hb : θ < π/2) (H x y : ℝ) :
    ContinuousOn (delta c s W H x y) (Icc (-θ) θ) := by
  have p : Continuous (leftArg c s W) := by unfold leftArg position; fun_prop
  have q : Continuous (rightArg c s W) := by unfold rightArg position; fun_prop
  have g (t : ℝ) (ht : t ∈ Icc (-θ) θ) :=
    branch e.left e.right e.radius e.inside ((abs_le.mpr ht).trans_lt hb)
  have a := p.continuousOn.clog (fun t ht => (g t ht).1)
  have b := q.continuousOn.clog (fun t ht => (g t ht).2)
  unfold delta AngleLocal.phase
  fun_prop

theorem exponent_eq (hr : 0 < r) (hu : 0 < u) (hw : W = r*exp (-u))
    (c s H x y a t : ℝ) :
    shiftedPhase c s r W H x y u a t = delta c s W H x y t + (a:ℂ)*Z (t/u) := by
  have e : log W = log r-u := by
    rw [hw,log_mul hr.ne' (exp_pos _).ne',log_exp,sub_eq_add_neg]
  unfold shiftedPhase delta AngleLocal.phase Z
  rw [e]
  push_cast
  have h : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  field_simp
  ring

theorem shift_eq (hr : 0 < r) (hu : 0 < u) (hw : W = r*exp (-u)) (c s H x y θ : ℝ) :
    shift c s r W H x y u θ =
      tilt (delta c s W H x y) (fun t => Z (t/u)) u θ := by
  funext a
  simp_rw [shift,exponent_eq hr hu hw,tilt]

end AngleTilt