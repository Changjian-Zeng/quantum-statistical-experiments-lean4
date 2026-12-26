import AngularFourth

noncomputable section
namespace AngleQuartic
open AngleContact AngleJets Real
open Complex (I)

def leading (p q z : ℝ) := ((-q/2:ℝ):ℂ) + ((p-z/6:ℝ):ℂ) * I

variable {c s R L t H x y : ℝ}

theorem errorBound_pos (h : 0 < L) : 0 < errorBound L := by
  unfold errorBound fourthBound
  positivity

theorem phase_bound (e : Interior c s R) (hh : 0 < H) (lo : 0 ≤ y) (up : y ≤ 1)
    (left : s*R/c ≤ L) (right : c*R/(s-c*R) ≤ L) (ht : |t| ≤ π/4) (x : ℝ) :
    let f := AngleLocal.phase c s R H (H*x) (H*y)
    ‖(f t - f 0) - leading (H*d₁ c s x y R*t) (H*d₂ c s y R*t^2) (H*d₃ c s y R*t^3)‖ ≤
      errorBound L * H * |t|^4 := by
  let f := AngleLocal.phase c s R H (H*x) (H*y)
  have small {u : ℝ} (hu : |u| ≤ |t|) : |u| < π/2 :=
    (hu.trans ht).trans_lt (by linarith only [Real.pi_pos])
  have a (u : ℝ) (hu : |u| ≤ |t|) : HasDerivAt f (deriv f u) u :=
    (angular_first e (small hu) H x y).differentiableAt.hasDerivAt
  have b (u : ℝ) (hu : |u| ≤ |t|) :
      HasDerivAt (deriv f) (deriv (deriv f) u) u :=
    (angular_second e (small hu) H x y).differentiableAt.hasDerivAt
  have res := third_bound a b (fun u hu => angular_third e (small hu) H x y)
    (fun u hu => turn_deriv e (small hu) H y)
    (fun u hu => fourth_bound e hh lo up left right (small hu))
  obtain ⟨d₁e,d₂e,_⟩ := phase_origin e H x y
  unfold f at res
  rw [d₁e.deriv,d₂e.deriv,turn_zero] at res
  dsimp only
  refine le_trans ?_ (res.trans_eq (show fourthBound L * H / 6 * |t|^4 =
    errorBound L * H * |t|^4 by unfold errorBound; ring))
  apply le_of_eq
  congr 1
  unfold leading
  push_cast
  ring

theorem scaled_bound (e : Interior c s R) (hh : 0 < H) (lo : 0 ≤ y) (up : y ≤ 1)
    (left : s*R/c ≤ L) (right : c*R/(s-c*R) ≤ L) {lam v : ℝ} (ht : |lam*v| ≤ π/4) (x : ℝ) :
    let f := AngleLocal.phase c s R H (H*x) (H*y)
    ‖(f (lam*v) - f 0) - leading ((H*d₁ c s x y R*lam)*v)
      ((H*d₂ c s y R*lam^2)*v^2) ((H*d₃ c s y R*lam^3)*v^3)‖ ≤
      errorBound L * (H * lam^4) * v^4 := by
  have res := phase_bound e hh lo up left right ht x
  dsimp only at res ⊢
  rw [mul_pow lam v 2,mul_pow lam v 3,← mul_assoc,← mul_assoc,← mul_assoc,
    show |lam*v|^4 = (lam*v)^4 by rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,pow_mul,sq_abs]] at res
  exact res.trans_eq (by ring)

end AngleQuartic