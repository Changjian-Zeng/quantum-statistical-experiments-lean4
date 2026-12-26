import AirySigns

noncomputable section
namespace AirySlope
open Set Filter Topology

variable {A B : ℝ → ℝ} {x : ℝ}

theorem slope_signs (s : Solution A B) (hx : 0 ≤ x) :
    0 < g A B x ∧ deriv (g A B) x = g A B x ^ 2 - x ∧
      0 < deriv (g A B) x ∧ deriv (deriv (g A B)) x < 0 := by
  have a := s.positive x hx
  have e : deriv (g A B) =ᶠ[𝓝 x] dg A B := by
    filter_upwards [(s.first x).continuousAt.eventually_ne a.ne'] with y hy
    exact (g_deriv s hy).deriv
  refine ⟨div_pos (neg_pos.mpr (B_negative s hx)) a,(g_deriv s a.ne').deriv,?_,?_⟩
  · rw [(g_deriv s a.ne').deriv]
    exact dg_positive s hx
  rw [e.deriv_eq,(dg_deriv s a.ne').deriv,ddg_eq B a.ne']
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (H_positive s hx)) (pow_pos a _)

theorem log_signs (s : Solution A B) (hx : 0 ≤ x) :
    let f := fun y => Real.log (A y)
    deriv f x < 0 ∧ deriv (deriv f) x < 0 ∧ 0 < deriv (deriv (deriv f)) x := by
  have a := s.positive x hx
  dsimp only
  rw [(first_log s a.ne').deriv,(second_log s a.ne').deriv,(third_log s a.ne').deriv,
    ddg_eq B a.ne']
  exact ⟨neg_lt_zero.mpr (slope_signs s hx).1,neg_lt_zero.mpr (dg_positive s hx),
    neg_pos.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (H_positive s hx)) (pow_pos a _))⟩

theorem airy_slope (ha : Differentiable ℝ A) (hb : Differentiable ℝ (deriv A))
    (eq : ∀ t, deriv (deriv A) t = t * A t) (pos : ∀ t, 0 ≤ t → 0 < A t)
    (decay : Tendsto (deriv A) atTop (𝓝 0)) (hx : 0 ≤ x) :
    let f := fun y => Real.log (A y)
    let u := fun y => -deriv A y / A y
    0 < u x ∧ deriv u x = u x ^ 2 - x ∧ 0 < deriv u x ∧ deriv (deriv u) x < 0 ∧
    deriv f x < 0 ∧ deriv (deriv f) x < 0 ∧ 0 < deriv (deriv (deriv f)) x := by
  have s : Solution A (deriv A) :=
    ⟨fun t => (ha t).hasDerivAt,fun t => by rw [← eq]; exact (hb t).hasDerivAt,pos,decay⟩
  obtain ⟨h,e,l,r⟩ := slope_signs s hx
  exact ⟨h,e,l,r,log_signs s hx⟩

end AirySlope
