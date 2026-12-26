import QuantumCommon.ArcTail

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}


theorem arc_constants {D : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) :
    0 < arcDepth c s u v ∧ 0 < arcRange p q c s u v r ∧
    0 < arcBand p q r u v a b (D+1) := by
  have hε := (arc_quadratic hp hp' hq hq' hc hs huv h).1
  obtain ⟨hu,_,_,_,hw,_,ha,hb,hr,hr',_⟩ := h
  have hK := (spin_slope_pos hp hp').trans_le (le_max_left (spinSlope p) (spinSlope q))
  have hU := arc_upper_pos hr hr' ha hb p u v
  exact ⟨arc_depth_pos hc hu hw,hε,mul_pos hK (sqrt_pos.mpr (by positivity))⟩

set_option maxHeartbeats 1400000 in
theorem arc_threshold {R : ℕ} {D L M C : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r)
    (hC : 0 < C) (hL : 0 < L) :
    ∃ W P : ℝ, 1 ≤ W ∧ 1 ≤ P ∧
    ∀ {n m : ℕ} {w H S T g γ κ α : ℝ}, 0 < n → W ≤ w → P < n/w^3 →
    T=n*bandLevel p q s a b r ℓ → H ≤ n/w^2 →
    arcTail n m p q c s r D L γ κ α w H S C T g R →
    bandScalarTests n m p q c s (arcDepth c s u v) L M γ κ α w H
      (T-n/w^2) S C T g (arcBand p q r u v a b (D+1)) R := by
  obtain ⟨hη,hε,hB⟩ := arc_constants (D:=D) hp hp' hq hq' hc hs huv h
  obtain ⟨U,hU,hu⟩ := arc_rates hc hs huv hη
  have ht := h
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',_⟩ := ht
  let δ := min r (1/2-r) / 2
  have hδ : 0 < δ := half_pos (lt_min hr (sub_pos.mpr hr'))
  have h₁ : 2*δ ≤ r := by unfold δ;linarith [min_le_left r (1/2-r)]
  have h₂ : 2*δ ≤ 1/2-r := by unfold δ;linarith [min_le_right r (1/2-r)]
  let ε := arcRange p q c s u v r
  let F := arcBand p q r u v a b (D+1)/max (spinSlope p) (spinSlope q)
  let W := max 1 (max ((D+1)/δ) (max (2*(1+(D+1))/ε+1) (32*(1+U*F^3))))
  let P := max 1 (max (4*sourceOffset δ) (max (M/(δ*(√((a+b)/4))^3))
    (max (2*(R:ℝ)) (4*C*√F/L))))
  refine ⟨W,P,le_max_left _ _,le_max_left _ _,?_⟩
  intro n m w H S T g γ κ α hn hw hP hT hH hres
  unfold W at hw
  unfold P at hP
  simp only [max_le_iff] at hw
  simp only [max_lt_iff] at hP
  obtain ⟨hw₁,hw₂,hw₃,hw₄⟩ := hw
  obtain ⟨hp₁,hp₂,hp₃,hp₄,hp₅⟩ := hP
  have hd : (D+1)/w ≤ δ := by
    rw [div_le_iff₀ (by linarith : 0 < w),mul_comm]
    exact (div_le_iff₀ hδ).mp hw₂
  have he : 2*(1+(D+1)) < ε*w := by
    rw [mul_comm ε w]
    exact (div_lt_iff₀ (show 0 < ε from hε)).mp (show 2*(1+(D+1))/ε < w by linarith only [hw₃])
  have hm := (div_lt_iff₀ (by positivity : 0 < δ*(√((a+b)/4))^3)).mp hp₃
  rw [mul_comm] at hm
  exact arc_tail_scalar hp hp' hq hq' hc hs huv h hn hw₁ hC hT hH hδ h₁ h₂ hd he
    hp₁.le hp₂.le hm.le hp₄.le hL hU hu hB hw₄ hp₅.le hres

end QuantumCommon
