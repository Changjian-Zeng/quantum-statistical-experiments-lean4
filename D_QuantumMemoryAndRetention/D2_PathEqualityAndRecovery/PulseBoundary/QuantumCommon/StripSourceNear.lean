import QuantumCommon.StripSourceCorner

noncomputable section
namespace QuantumCommon
open Real

variable {p q c s u v ℓ a b r : ℝ}

theorem strip_source_near
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) :
    ∃ δ η W P : ℝ, 0 < δ ∧ 0 < η ∧ 1 ≤ W ∧ 1 ≤ P ∧
    ∀ {m : ℕ} {w t f : ℝ} (j : Fin (m/2+1)), 0 < m → W ≤ w → P < m/w^3 →
    |(j.val:ℝ)/m-r| ≤ δ → stripZone (bandLevel p q s a b r ℓ) w (t/m) →
    stripZone (bandLevel p q s a b r ℓ) w (f/m) →
    let z := (j.val:ℝ)/m
    let H := m-2*j.val
    let X := arcCut p z (t/m)
    let Y := arcCut q z (f/m)
    η ≤ z ∧ z ≤ 1/2-η ∧ η*m ≤ H ∧
    stripRound p η ≤ η*H ∧ stripRound q η ≤ η*H ∧
    (X,Y) ∈ phaseRegion c s (2*η) ∧ 0 < phaseDeficit c s X Y := by
  obtain ⟨hη,hε,_⟩ := arc_constants (D:=0) hp hp' hq hq' hc hs huv h
  have h₀ := h
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',_⟩ := h₀
  let ε := arcRange p q c s u v r
  let A := arcDepth c s u v
  let η := min A (min r (1/2-r)/2)
  have he : 0 < η := lt_min hη (half_pos (lt_min hr (sub_pos.mpr hr')))
  have he₁ : 2*η ≤ r := by
    have h₁ := (min_le_right A (min r (1/2-r)/2))
    unfold η
    linarith only [h₁,min_le_left r (1/2-r)]
  have he₂ : 2*η ≤ 1/2-r := by
    have h₂ := (min_le_right A (min r (1/2-r)/2))
    unfold η
    linarith only [h₂,min_le_right r (1/2-r)]
  let δ := min η (ε/8)
  let P := max 1 (max (stripRound p η) (stripRound q η)/η^2)
  have he₃ : 0 < ε := hε
  refine ⟨δ,η,max 1 (8/ε),P,by unfold δ; positivity,he,le_max_left _ _,le_max_left _ _,?_⟩
  intro m w t f j hm hw hP hz ht hf z H X Y
  have hm' : (0:ℝ) < m := by positivity
  obtain ⟨hw₁,hw₂⟩ := max_le_iff.mp hw
  have hw₀ := zero_lt_one.trans_le hw₁
  have hd : 1/w^2 ≤ ε/8 := by
    refine (one_div_le_one_div_of_le hw₀ (show w ≤ w^2 by nlinarith only [hw₁])).trans ?_
    rw [div_le_div_iff₀ hw₀ (by norm_num : (0:ℝ) < 8)]
    linarith only [(div_le_iff₀ he₃).mp hw₂]
  obtain ⟨hz₀,hz'⟩ := le_min_iff.mp hz
  have hw' : 2*(1/w^2+|z-r|) < ε := by
    unfold z
    linarith only [hz',hd,he₃]
  obtain ⟨hreg,hgap,_⟩ := arc_in_region hp hp' hq hq' hc hs huv h
    (by positivity : 0 < 1/w^2) hw' ht.1 ht.2 hf.1 hf.2
  have hg : 2*η ≤ 2*A := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have h₁ : η ≤ z := by unfold z; linarith only [(abs_le.mp hz₀).1,he₁]
  have h₂ : z ≤ 1/2-η := by unfold z; linarith only [(abs_le.mp hz₀).2,he₂]
  have hh : η*m ≤ (H:ℝ) := by
    unfold H
    rw [Nat.cast_sub (by omega : 2*j.val ≤ m),Nat.cast_mul,Nat.cast_ofNat]
    linarith only [(div_le_iff₀ hm').mp h₂,mul_pos he hm']
  have hbound : max (stripRound p η) (stripRound q η) ≤ η*H := by
    have h₃ := (max_lt_iff.mp hP).2.trans_le
      (div_le_self hm'.le (one_le_pow₀ hw₁))
    have hf₀ := (div_lt_iff₀ (sq_pos_of_pos he)).mp h₃
    linarith only [hf₀,mul_le_mul_of_nonneg_left hh he.le]
  have h₃ := sub_le_sub_left hg 1
  refine ⟨h₁,h₂,hh,(le_max_left _ _).trans hbound,(le_max_right _ _).trans hbound,
    ⟨⟨⟨⟨hg.trans hreg.1.1.1.1,hreg.1.1.1.2.trans h₃⟩,
      ⟨hg.trans hreg.1.1.2.1,hreg.1.1.2.2.trans h₃⟩⟩,hreg.1.2⟩,hreg.2⟩,?_⟩
  exact lt_of_lt_of_le (by positivity) hgap

end QuantumCommon
