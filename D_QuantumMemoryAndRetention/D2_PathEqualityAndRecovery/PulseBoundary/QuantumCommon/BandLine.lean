import QuantumCommon.SourceTilt
import QuantumCommon.TargetTangent
import QuantumCommon.TargetWindows
import QuantumCommon.SourceSize

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real

variable {p q c s r a b e L t v γ x y w P T : ℝ} {m n : ℕ}

def bandMargin (m : ℕ) (p q c s t v γ : ℝ) : Prop :=
  ∀ j : Fin (m/2+1),
    let x := targetReach p m j t
    let y := targetReach q m j v
    let h := m-2*j.val
    0 ≤ x → 0 ≤ y →
    x ≤ h ∧ y ≤ h ∧ targetGapReal c s h x y γ ∧ targetGapReal c s h y x γ

theorem band_line (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hr : 0 < r) (hr' : r < 1/2) (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < L) (hx : a*spinSlope p=L) (hy : b*spinSlope q=1)
    (he : e = targetRoot s L) (hz : (a+b)*spinSlope r=L+1-2*e)
    (hm : 0 < m) (hg : 0 < γ)
    (h : a*t+b*v+max L 1*γ^2*m ≤
      m*sourceLine p q r a b e - (a+b)*log (√m)) :
    bandMargin m p q c s t v γ := by
  subst e
  obtain ⟨h₁,h₂,h₃,h₄⟩ := target_root hc hs hu hL
  intro j x y k hX hY
  have hj : 2*j.val ≤ m := by omega
  have hlo := source_tilt_lower hm hj hp hp' hq hq' hr hr' ha hb hx hy hz
  have hxp : L*x = a*(t-spinEnergy p m j.val) := by
    rw [← hx, mul_assoc, show x=(t-spinEnergy p m j.val)/spinSlope p from rfl,
      mul_div_cancel₀ _ (spin_slope_pos hp hp').ne']
  have hyq : y = b*(v-spinEnergy q m j.val) := by
    calc
      y = b*spinSlope q*y := by rw [hy,one_mul]
      _ = _ := by rw [mul_assoc, show y=(v-spinEnergy q m j.val)/spinSlope q from rfl,
        mul_div_cancel₀ _ (spin_slope_pos hq hq').ne']
  refine target_tangent hc hs hu hX hY hL h₁ h₂ h₃ h₄.ge hg ?_
  have hk : (k:ℝ) ≤ m := by exact_mod_cast Nat.sub_le m (2*j.val)
  have hh := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ max L 1*γ^2)
  unfold k at *
  linarith only [h.trans hlo,hh,hxp,hyq]

end QuantumCommon
