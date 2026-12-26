import QuantumCommon.ArcIdentity

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}


def arcGap (c s i j y : ℝ) : ℝ := (s*j-c*i)^2-y

def arcCut (p z t : ℝ) : ℝ := (t-spinDiv z p) / ((1-2*z)*spinSlope p)

theorem arc_cut_eq {t : ℝ} (hp : 0 < p) (hp' : p < 1/2) (hz : z < 1/2) :
    spinDiv z p + (1-2*z)*spinSlope p*arcCut p z t = t := by
  unfold arcCut
  rw [mul_div_cancel₀ _ (mul_pos (by linarith) (spin_slope_pos hp hp')).ne']
  ring

theorem arc_gap_identity {t f : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) (hz : 0 < z) (hz' : z < 1/2)
    (hi : i^2+j^2=1) (ht : arcEnergy p z i=t) :
    (1-2*z)*arcGap c s i j (arcCut q z f) =
      a*(bandLevel p q s a b r ℓ-t)+b*(bandLevel p q s a b r ℓ-f) +
      (a+b)*(spinDiv z r + (1-2*z)*spinSlope r*(u*j-v*i)^2) := by
  have he := arc_identity hp hp' hq hq' h hz (by linarith) hi
  rw [ht] at he
  have hf := arc_cut_eq (t:=f) hq hq' hz'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hb,_⟩ := h
  unfold arcEnergy at he
  unfold arcGap
  linear_combination he - b*hf - (1-2*z)*((s*j-c*i)^2-arcCut q z f)*hb

theorem arc_gap_lower {t f d : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) (hz : 0 < z) (hz' : z < 1/2)
    (hi : i^2+j^2=1) (ht : arcEnergy p z i=t) (hd : 0 ≤ d)
    (h₁ : d/4 ≤ bandLevel p q s a b r ℓ-t) (h₂ : d/4 ≤ bandLevel p q s a b r ℓ-f) :
    (a+b)/4*(d+(z-r)^2) ≤ arcGap c s i j (arcCut q z f) := by
  have he := arc_gap_identity (f:=f) hp hp' hq hq' h hz hz' hi ht
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',_⟩ := h
  have h₃ := arc_div hz (by linarith) hr (by linarith)
  have h₄ := spin_slope_pos hr hr'
  have h₅ := mul_nonneg (mul_nonneg (show 0 ≤ 1-2*z by linarith) h₄.le) (sq_nonneg (u*j-v*i))
  have hh : (a+b)/4*(d+(z-r)^2) ≤ (1-2*z)*arcGap c s i j (arcCut q z f) := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,mul_le_mul_of_nonneg_left h₂ hb.le,
      mul_le_mul_of_nonneg_left (add_le_add h₃ h₅) (add_pos ha hb).le]
  have hn := nonneg_of_mul_nonneg_right ((show 0 ≤ (a+b)/4*(d+(z-r)^2) by positivity).trans hh)
    (by linarith : 0 < 1-2*z)
  exact hh.trans (mul_le_of_le_one_left hn (by linarith))

end QuantumCommon
