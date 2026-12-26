import QuantumCommon.DriftLocal
import QuantumCommon.StripSourceMinimum

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}

variable {u v ρ δ L U W P : ℝ} {z : ℝ → ℝ → ℝ}


theorem strip_location
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (htie : arcTie p q x y u v ℓ a b r) (hV : V=bandLevel p q y a b r ℓ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hC : 0 < C) (hL : 0 < L)
    (hz : driftLipschitz V ρ C z) (hr : z V V=r) :
    ∃ H d W : ℝ, 0 < H ∧ 0 < d ∧ 1 ≤ W ∧
      ∀ w : ℝ, W ≤ w → driftFixed p q x y V r δ L U w z →
      stripRegular V H d w (fun t f => stripCost p q x y (z t f) t f) ∧
      ∀ t f, stripZone V w t → stripZone V w f → 0 ≤ z t f ∧ z t f ≤ 1 := by
  obtain ⟨H,d,W,hH,hd,hW,hR⟩ := strip_minimum_regular (D:=1) hp hp' hq hq' hx hy hu htie
  obtain ⟨_,_,_,_,_,_,_,_,hr₀,hr₁,_⟩ := htie
  refine ⟨H,d,max W (max (4/ρ) (max (8*C) (max (1/δ) (1/r)))),hH,hd,
    hW.trans (le_max_left _ _),?_⟩
  intro w hw hg
  simp only [max_le_iff] at hw
  obtain ⟨hw,h₁,h₂,h₃,h₄⟩ := hw
  have hw' : 1 ≤ w := hW.trans hw
  have hw₀ : 0 < w := by linarith
  have hρ' : 4*(1/w^2) ≤ ρ := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [(div_le_iff₀ hρ).mp h₁,mul_le_mul_of_nonneg_left (show w ≤ w^2 by nlinarith) hρ.le]
  have hδ' : 1/w ≤ δ := by
    rw [div_le_iff₀ hw₀]; linarith [(div_le_iff₀ hδ).mp h₃]
  have hd' : 8*C ≤ 1*w := by linarith
  constructor
  · have hmin := (hg.shape hδ').minimum hw₀ hρ' hL.le hC.le hd' hr hz
    rw [hV] at hmin ⊢
    exact hR hw hmin
  intro t f ht hf
  have hnear := drift_near hw₀ hρ' hC.le hd' hr hz ht hf
  have hsmall : 1/w ≤ r := by
    rw [div_le_iff₀ hw₀]; linarith [(div_le_iff₀ hr₀).mp h₄]
  rw [abs_le] at hnear
  constructor <;> linarith

end QuantumCommon
