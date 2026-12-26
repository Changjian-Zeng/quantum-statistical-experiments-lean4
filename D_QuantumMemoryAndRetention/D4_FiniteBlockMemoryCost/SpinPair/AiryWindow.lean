import AiryStability

noncomputable section
namespace AiryWindow
open AirySlope Set

theorem airy_window {A B : ℝ → ℝ} (s : Solution A B) :
    ∃ r > 0, ∀ M : ℝ, 0 ≤ M → ∀ k V : ℝ, 0 < k → k ≤ V →
    ∃ η > 0, ∃ μ > 0, ∀ (f F : ℝ → ℝ) (x : ℝ),
    Differentiable ℝ f → Differentiable ℝ (deriv f) → Differentiable ℝ (deriv (deriv f)) →
    f x ∈ Icc (-r) M → deriv f x ∈ Icc (-V) (-k) →
    |deriv (deriv f) x| ≤ η → |deriv (deriv (deriv f)) x| ≤ η →
    |deriv F x - deriv (profile A f) x| ≤ η →
    |deriv (deriv F) x - deriv (deriv (profile A f)) x| ≤ η →
    |deriv (deriv (deriv F)) x - deriv (deriv (deriv (profile A f))) x| ≤ η →
    0 < A (f x) ∧ μ ≤ deriv F x ∧ deriv (deriv F) x ≤ -μ ∧ deriv (deriv (deriv F)) x ≤ -μ := by
  obtain ⟨r,hr,h⟩ := compact_control s
  refine ⟨r,hr,fun M hM k V hk hv => ?_⟩
  obtain ⟨c,hc,U,hu,bounds⟩ := h M hM
  have hv' := hk.trans_le hv
  refine ⟨_,tol_pos hc hu hk hv',_,half_pos (gap_pos hc hk),?_⟩
  intro f F x h₁ h₂ h₃ hx hvel hw hz e₁ e₂ e₃
  obtain ⟨a,l,b,d,u,v⟩ := bounds (f x) hx
  have p := hc.trans_le a
  rw [(profile_first s h₁ p.ne').deriv,first] at e₁
  rw [(profile_second s h₁ h₂ p.ne').deriv,second] at e₂
  rw [(profile_third s h₁ h₂ h₃ p.ne').deriv,third] at e₃
  refine ⟨p,stable_jet hc hu hk hv' l u b v d hvel hvel hvel hw hw hw hz e₁ ?_ ?_⟩
  · ring_nf at e₂ ⊢
    exact e₂
  · ring_nf at e₃ ⊢
    exact e₃

end AiryWindow
