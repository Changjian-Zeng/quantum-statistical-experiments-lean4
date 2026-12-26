import CubicBound

noncomputable section
namespace AngleTaylor
open AngleContact AngleJets Real
open Complex (I)

variable {c s R L t H x y : ℝ}

theorem errorBound_pos (h : 0 < L) : 0 < errorBound L := by
  unfold errorBound cubicBound
  positivity

theorem angular_bound (e : Interior c s R) (hh : 0 < H) (lo : 0 ≤ y) (up : y ≤ 1)
    (left : s*R/c ≤ L) (right : c*R/(s-c*R) ≤ L) (ht : |t| ≤ π/4) (x : ℝ) :
    let f := AngleLocal.phase c s R H (H*x) (H*y)
    ‖f t - (f 0 + t * (I * H * (d₁ c s x y R : ℂ)) +
      (t:ℂ)^2/2 * (-(H:ℂ) * (d₂ c s y R : ℂ)))‖ ≤ errorBound L * H * |t|^3 := by
  let f := AngleLocal.phase c s R H (H*x) (H*y)
  have small {u : ℝ} (hu : |u| ≤ |t|) : |u| < π/2 :=
    (hu.trans ht).trans_lt (by linarith only [Real.pi_pos])
  have a (u : ℝ) (hu : |u| ≤ |t|) : HasDerivAt f (deriv f u) u :=
    (angular_first e (small hu) H x y).differentiableAt.hasDerivAt
  have b (u : ℝ) (hu : |u| ≤ |t|) :
      HasDerivAt (deriv f) (deriv (deriv f) u) u :=
    (angular_second e (small hu) H x y).differentiableAt.hasDerivAt
  have res := transport_bound a b (fun u hu => angular_third e (small hu) H x y)
    (fun u hu => turn_bound e hh lo up left right (small hu))
  obtain ⟨d₁e,d₂e,_⟩ := phase_origin e H x y
  unfold f at res
  rw [d₁e.deriv,d₂e.deriv] at res
  exact res.trans_eq (by unfold errorBound; ring)

theorem stationary (e : Interior c s R) (hh : 0 < H) (lo : 0 ≤ y) (up : y ≤ 1)
    (left : s*R/c ≤ L) (right : c*R/(s-c*R) ≤ L) (ht : |t| ≤ π/4)
    (zero : d₁ c s x y R = 0) :
    ‖(AngleLocal.phase c s R H (H*x) (H*y) t - AngleLocal.phase c s R H (H*x) (H*y) 0) +
      ((H*d₂ c s y R*t^2/2:ℝ):ℂ)‖ ≤ errorBound L * H * |t|^3 := by
  have b := angular_bound e hh lo up left right ht x
  dsimp only at b
  rw [zero,Complex.ofReal_zero,mul_zero,mul_zero,add_zero] at b
  apply le_trans _ b
  apply le_of_eq
  congr 1
  push_cast
  ring

end AngleTaylor