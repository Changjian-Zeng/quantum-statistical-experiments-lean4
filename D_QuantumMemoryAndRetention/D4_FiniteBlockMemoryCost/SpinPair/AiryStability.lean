import AiryChain

noncomputable section
namespace AiryWindow
open Set

def gap (c k : ℝ) := min (c*k) (min (c*k^2) (c*k^3))

def tol (c U k V : ℝ) := gap c k / (2*(1+3*U*V+U))

variable {c U k V : ℝ}

theorem gap_pos (hc : 0 < c) (hk : 0 < k) : 0 < gap c k := by
  unfold gap
  positivity

theorem tol_pos (hc : 0 < c) (hu : 0 < U) (hk : 0 < k) (hv : 0 < V) :
    0 < tol c U k V :=
  div_pos (gap_pos hc hk) (by positivity)

theorem stable_jet (hc : 0 < c) (hu : 0 < U) (hk : 0 < k) (hv : 0 < V)
    {a b d v₁ v₂ v₃ w₁₂ w₁₃ w₂₃ z r₁ r₂ r₃ : ℝ}
    (a0 : c ≤ a) (a1 : a ≤ U) (b0 : c ≤ b) (b1 : b ≤ U) (d0 : c ≤ d)
    (h₁ : v₁ ∈ Icc (-V) (-k)) (h₂ : v₂ ∈ Icc (-V) (-k)) (h₃ : v₃ ∈ Icc (-V) (-k))
    (h₁₂ : |w₁₂| ≤ tol c U k V) (h₁₃ : |w₁₃| ≤ tol c U k V)
    (h₂₃ : |w₂₃| ≤ tol c U k V) (hz : |z| ≤ tol c U k V)
    (e₁ : |r₁ - (-a * v₁)| ≤ tol c U k V)
    (e₂ : |r₂ - (-b*v₁*v₂ - a*w₁₂)| ≤ tol c U k V)
    (e₃ : |r₃ - (d*v₁*v₂*v₃ - b*(w₁₂*v₃+w₁₃*v₂+w₂₃*v₁) - a*z)| ≤ tol c U k V) :
    gap c k / 2 ≤ r₁ ∧ r₂ ≤ -(gap c k / 2) ∧ r₃ ≤ -(gap c k / 2) := by
  let t := tol c U k V
  have ht : 0 < t := tol_pos hc hu hk hv
  have scale : t * (2*(1+3*U*V+U)) = gap c k := by
    exact div_mul_cancel₀ _ (by positivity)
  have m₁ : k ≤ -v₁ := by linarith [h₁.2]
  have m₂ : k ≤ -v₂ := by linarith [h₂.2]
  have m₃ : k ≤ -v₃ := by linarith [h₃.2]
  have pa := hc.trans_le a0
  have pb := hc.trans_le b0
  have pd := hc.trans_le d0
  have pv₁ := hk.trans_le m₁
  have pv₂ := hk.trans_le m₂
  have q₁ : c*k ≤ a*(-v₁) := by gcongr
  have q₂ : c*k^2 ≤ b*(-v₁)*(-v₂) := by rw [pow_two,← mul_assoc]; gcongr
  have q₃ : c*k^3 ≤ d*(-v₁)*(-v₂)*(-v₃) := by
    rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]
    gcongr
  have term {w v : ℝ} (hw : |w| ≤ t) (h : v ∈ Icc (-V) (-k)) : |w*v| ≤ t*V := by
    rw [abs_mul]
    exact mul_le_mul hw (abs_le.mpr ⟨h.1,by linarith [h.2]⟩) (abs_nonneg _) ht.le
  have rem : |w₁₂*v₃+w₁₃*v₂+w₂₃*v₁| ≤ 3*t*V := by
    have l := abs_add_le (w₁₂*v₃) (w₁₃*v₂)
    have r := abs_add_le (w₁₂*v₃+w₁₃*v₂) (w₂₃*v₁)
    linarith only [l,r,term h₁₂ h₃,term h₁₃ h₂,term h₂₃ h₁]
  have bound {w : ℝ} (hw : |w| ≤ t) : -(U*t) ≤ a*w := by
    apply (abs_le.mp ?_).1
    rw [abs_mul,abs_of_pos (hc.trans_le a0)]
    exact mul_le_mul a1 hw (abs_nonneg _) hu.le
  have br : -(U*(3*t*V)) ≤ b*(w₁₂*v₃+w₁₃*v₂+w₂₃*v₁) := by
    apply (abs_le.mp ?_).1
    rw [abs_mul,abs_of_pos (hc.trans_le b0)]
    exact mul_le_mul b1 rem (abs_nonneg _) hu.le
  have l₁ : gap c k ≤ c*k := min_le_left _ _
  have l₂ : gap c k ≤ c*k^2 := (min_le_right _ _).trans (min_le_left _ _)
  have l₃ : gap c k ≤ c*k^3 := (min_le_right _ _).trans (min_le_right _ _)
  have pos : 0 < U*t*V := by positivity
  have pos' : 0 < U*t := by positivity
  change |r₁ - (-a * v₁)| ≤ t at e₁
  change |r₂ - (-b*v₁*v₂ - a*w₁₂)| ≤ t at e₂
  change |r₃ - (d*v₁*v₂*v₃ - b*(w₁₂*v₃+w₁₃*v₂+w₂₃*v₁) - a*z)| ≤ t at e₃
  refine ⟨?_,?_,?_⟩
  · linarith only [scale,q₁,l₁,(abs_le.mp e₁).1,pos,pos']
  · linarith only [scale,q₂,l₂,(abs_le.mp e₂).2,bound h₁₂,pos]
  linarith only [scale,q₃,l₃,(abs_le.mp e₃).2,br,bound hz]

end AiryWindow
