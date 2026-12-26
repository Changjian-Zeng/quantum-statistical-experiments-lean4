import TiltShift

noncomputable section
namespace AngleTilt
open Real AngleContact AngleCubic Set

variable {c s W r u θ : ℝ}

theorem shift_at (e : Interior c s W) (hr : 0 < r) (hu : 0 < u) (hw : W = r*exp (-u))
    (ha : 0 ≤ θ) (hb : θ < π/2) (H x y : ℝ) (k : ℕ) (a : ℝ) :
    iteratedDeriv k (shift c s r W H x y u θ) a =
      (2*π*u)⁻¹ * ∫ t in -θ..θ, ((Z (t/u))^k *
        Complex.exp (shiftedPhase c s r W H x y u a t)).re := by
  have h : Continuous (fun t => Z (t/u)) := by unfold Z; fun_prop
  rw [shift_eq hr hu hw,tilt_deriv ha (delta_continuous e hb H x y) h.continuousOn]
  simp_rw [exponent_eq hr hu hw,insert,term]

theorem shift_deriv (e : Interior c s W) (hr : 0 < r) (hu : 0 < u) (hw : W = r*exp (-u))
    (ha : 0 ≤ θ) (hb : θ < π/2) (H x y : ℝ) (k : ℕ) :
    iteratedDeriv k (shift c s r W H x y u θ) 0 =
      (2*π*u)⁻¹ * ∫ t in -θ..θ, ((Z (t/u))^k * Complex.exp (delta c s W H x y t)).re := by
  rw [shift_eq hr hu hw]
  have h : Continuous (fun t => Z (t/u)) := by unfold Z; fun_prop
  exact at_zero ha (delta_continuous e hb H x y) h.continuousOn u k

end AngleTilt