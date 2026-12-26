import QuantumCommon.StripSourceDelta
import QuantumCommon.StripSourceMin

noncomputable section
namespace QuantumCommon
open Real

variable {p q c s u v ℓ a b r D : ℝ}

set_option maxHeartbeats 1200000 in
theorem strip_source_regular
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) :
    ∃ C d W : ℝ, 0 < C ∧ 0 < d ∧ 1 ≤ W ∧
    ∀ {w z : ℝ}, W ≤ w → |z-r| ≤ D/w →
      stripResponse (bandLevel p q s a b r ℓ) C d w (stripCost p q c s z) := by
  obtain ⟨η,A,B,W,hη,hA,hB,hW,hreg⟩ := strip_source_region (D:=D) hp hp' hq hq' hc hs huv h
  obtain ⟨_,U,_,hU,hrate⟩ := phase_rate_uniform hc hs huv hη
  obtain ⟨l,u',hl,hu',hshift⟩ := phase_shift_uniform hc hs huv hη
  have hp₁ := spin_slope_pos hp hp'
  have hq₁ := spin_slope_pos hq hq'
  let L := min (spinSlope p)⁻¹ (spinSlope q)⁻¹
  let K := max (spinSlope p)⁻¹ (spinSlope q)⁻¹
  let C := max (U*B^3) (u'*B*K)
  have hL : 0 < L := lt_min (inv_pos.mpr hp₁) (inv_pos.mpr hq₁)
  refine ⟨C,l*A*L,W,lt_max_of_lt_left (by positivity),by positivity,hW,?_⟩
  intro w z hw hz
  have hw' := zero_lt_one.trans_le (hW.trans hw)
  constructor
  · intro t f ht hf
    obtain ⟨hz₁,hz₂,hp,_,_,hh⟩ := hreg hw hz ht hf
    have hs' := (hrate _ _ hp).2
    have hz' : 0 < 1-2*z := by linarith
    unfold stripCost
    calc
      _ ≤ (1-2*z)*(U*(B/w)^3) := mul_le_mul_of_nonneg_left
        (hs'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) hh 3) hU.le)) hz'.le
      _ ≤ U*(B/w)^3 := mul_le_of_le_one_left (by positivity) (by linarith)
      _ = U*B^3/w^3 := by ring
      _ ≤ C/w^3 := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro t f T F ht hf hT hF htt hff
    obtain ⟨_,hz₂,hreg₀,_,_,hhi⟩ := hreg hw hz ht hf
    obtain ⟨_,_,hreg₁,hd,hlo,_⟩ := hreg hw hz hT hF
    obtain ⟨h₁,h₂,h₃,h₄⟩ := strip_delta_cut hp₁ hq₁ hz₂ htt hff
    obtain ⟨he,he'⟩ := hshift _ _ _ _ hreg₁ hd
      ⟨hreg₀.1.1.1.1,h₁⟩ ⟨hreg₀.1.1.2.1,h₂⟩
    have hh : 0 < 1-2*z := by linarith
    have he₀ := mul_le_mul_of_nonneg_left he hh.le
    have he₁ := mul_le_mul_of_nonneg_left he' hh.le
    rw [mul_left_comm (1-2*z) (l*_)] at he₀
    rw [mul_left_comm (1-2*z) (u'*_)] at he₁
    have hδ := strip_delta_transfer hw' hA hB hl hu'
      (mul_nonneg hh.le (add_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)))
      hlo hhi h₃ h₄ he₀ he₁
    unfold stripCost
    rw [← mul_sub]
    exact ⟨hδ.1,hδ.2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) hw'.le)
      (add_nonneg (sub_nonneg.mpr htt) (sub_nonneg.mpr hff)))⟩

end QuantumCommon
