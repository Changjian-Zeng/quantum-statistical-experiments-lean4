import QuantumCommon.DriftWindow
import QuantumCommon.StripSourceMin

noncomputable section
namespace QuantumCommon
open Real

def driftShape (p q x y V r D L U w : ℝ) (z : ℝ → ℝ → ℝ) : Prop :=
  ∀ t f, stripZone V w t → stripZone V w f → ∀ v : ℝ, |v-r| ≤ D/w →
    L*((v-z t f)^2/w+|v-z t f|^3) ≤
      stripCost p q x y v t f - stripCost p q x y (z t f) t f ∧
    stripCost p q x y v t f - stripCost p q x y (z t f) t f ≤
      U*((v-z t f)^2/w+|v-z t f|^3)

variable {p q x y V r D L U w t f v ρ C : ℝ} {z : ℝ → ℝ → ℝ}

theorem drift_zone (hw : 0 < w) (ht : stripZone V w t) : |t-V| ≤ 4*(1/w^2) := by
  rw [abs_sub_comm,abs_of_nonneg (le_trans (by positivity) ht.1)]
  exact ht.2

theorem drift_near (hw : 0 < w) (hρ : 4*(1/w^2) ≤ ρ)
    (hC : 0 ≤ C) (hs : 8*C ≤ D*w) (hr : z V V = r) (hz : driftLipschitz V ρ C z)
    (ht : stripZone V w t) (hf : stripZone V w f) : |z t f-r| ≤ D/w := by
  have hv : |V-V| ≤ ρ := by rw [sub_self,abs_zero]; exact le_trans (by positivity) hρ
  have h₁ := drift_zone hw ht
  have h₂ := drift_zone hw hf
  rw [← hr]
  refine (hz _ _ _ _ (h₁.trans hρ) (h₂.trans hρ) hv hv).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC).trans ?_
  rw [show C*(4*(1/w^2)+4*(1/w^2)) = 8*C/w^2 by ring,
    div_le_div_iff₀ (by positivity) hw]
  linarith only [mul_le_mul_of_nonneg_right hs hw.le]

theorem driftShape.minimum (h : driftShape p q x y V r D L U w z)
    (hw : 0 < w) (hρ : 4*(1/w^2) ≤ ρ) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hs : 8*C ≤ D*w) (hr : z V V = r) (hz : driftLipschitz V ρ C z) :
    stripMinimum p q x y V r D w z := by
  intro t f ht hf
  exact ⟨drift_near hw hρ hC hs hr hz ht hf,fun v hv =>
    sub_nonneg.mp (le_trans (by positivity) (h t f ht hf v hv).1)⟩

theorem driftShape.cost (h : driftShape p q x y V r D L U w z)
    (ht : stripZone V w t) (hf : stripZone V w f)
    {n k E : ℝ} (hn : 0 ≤ n) (hU : 0 ≤ U) (hk : |k/n-r| ≤ D/w)
    (he : driftCost n w k (z t f) ≤ E) :
    n*stripCost p q x y (k/n) t f ≤ n*stripCost p q x y (z t f) t f + U*E := by
  rw [← sub_le_iff_le_add',← mul_sub]
  refine (mul_le_mul_of_nonneg_left (h t f ht hf _ hk).2 hn).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he hU

end QuantumCommon
