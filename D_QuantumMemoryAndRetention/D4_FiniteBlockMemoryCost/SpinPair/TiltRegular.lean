import TiltQuotient

noncomputable section
namespace AngleLogTilt
open Real Filter Topology Set AngleTilt AngleCubic AngleContact

theorem airy_regular : Regular AiryEquation.value := by
  have h : Differentiable ℝ AiryEquation.value :=
    fun a => (AiryEquation.ode.1 a).differentiableAt
  have f : deriv AiryEquation.value = AiryEquation.velocity :=
    funext fun a => (AiryEquation.solve a).1
  have g : deriv (deriv AiryEquation.value) = fun a => a * AiryEquation.value a :=
    funext fun a => (AiryEquation.solve a).2
  intro k hk
  have t : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases t with rfl|rfl|rfl
  · simpa using h
  · rw [iteratedDeriv_succ,iteratedDeriv_zero,f]
    exact fun a => (AiryEquation.ode.2 a).differentiableAt
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,g]
  exact fun a => (hasDerivAt_id' a).differentiableAt.mul (h a)

theorem shift_regular {c s W r u θ : ℝ}
    (e : Interior c s W) (hr : 0 < r) (hu : 0 < u) (hw : W = r*exp (-u))
    (ha : 0 ≤ θ) (hb : θ < π/2) (H x y : ℝ) :
    Regular (shift c s r W H x y u θ) := by
  have h : Continuous (fun t => Z (t/u)) := by unfold Z; fun_prop
  have g := delta_continuous e hb H x y
  rw [shift_eq hr hu hw]
  intro k _
  rw [funext (tilt_deriv ha g h.continuousOn u k)]
  exact fun a => (insert_deriv ha g h.continuousOn u k a).differentiableAt

end AngleLogTilt