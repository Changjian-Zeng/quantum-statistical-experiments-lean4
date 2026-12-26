import QuantumCommon.StripSource
import QuantumCommon.ArcThreshold

noncomputable section
namespace QuantumCommon
open Real

variable {p q c s u v ℓ a b r D : ℝ}

theorem strip_source_domain
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) :
    ∃ δ W P : ℝ, 0 < δ ∧ 1 ≤ W ∧ 1 ≤ P ∧
    ∀ {n : ℕ} {w Z : ℝ} (k : Fin (n/2+1)), 0 < n → W ≤ w → P < n/w^3 →
      |Z-n*r| ≤ D*n/w → |(k.val:ℝ)-Z| ≤ √((n:ℝ)*w) →
      δ ≤ (k.val:ℝ)/n ∧ (k.val:ℝ)/n ≤ 1/2-δ ∧ |(k.val:ℝ)/n-r| ≤ (D+1)/w ∧
      2*(1+(D+1)) < arcRange p q c s u v r*w ∧ 4*sourceOffset δ ≤ n*(1/w^2) := by
  obtain ⟨_,hε,_⟩ := arc_constants (D:=D) hp hp' hq hq' hc hs huv h
  obtain ⟨_,_,_,_,_,_,_,_,hr,hr',_⟩ := h
  let δ := min r (1/2-r) / 2
  have hδ : 0 < δ := half_pos (lt_min hr (sub_pos.mpr hr'))
  have h₁ : 2*δ ≤ r := by unfold δ;linarith [min_le_left r (1/2-r)]
  have h₂ : 2*δ ≤ 1/2-r := by unfold δ;linarith [min_le_right r (1/2-r)]
  let ε := arcRange p q c s u v r
  refine ⟨δ,max 1 (max ((D+1)/δ) (2*(1+(D+1))/ε+1)),max 1 (4*sourceOffset δ),
    hδ,le_max_left _ _,le_max_left _ _,?_⟩
  intro n w Z k hn hw hP hZ hk
  simp only [max_le_iff] at hw
  simp only [max_lt_iff] at hP
  obtain ⟨hw₁,hw₂,hw₃⟩ := hw
  have hd : (D+1)/w ≤ δ := by
    rw [div_le_iff₀ (by linarith : 0 < w),mul_comm]
    exact (div_le_iff₀ hδ).mp hw₂
  have he : 2*(1+(D+1)) < ε*w := by
    rw [mul_comm ε w]
    exact (div_lt_iff₀ (show 0 < ε from hε)).mp (by linarith only [hw₃])
  have hn' : (0:ℝ) < n := by positivity
  obtain ⟨hl,hr,hz⟩ := (arc_strip hn' hw₁ hP.1.le hZ hd h₁ h₂ hδ).2.2 _ hk
  exact ⟨hl,hr,hz,he,hP.2.le.trans (arc_scale hn' hw₁)⟩

set_option maxHeartbeats 1200000 in
theorem strip_source_window {E : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) :
    ∃ C W P : ℝ, 0 < C ∧ 1 ≤ W ∧ 1 ≤ P ∧
    ∀ {n : ℕ} {w H T Z t J : ℝ} (k : Fin (n/2+1)), 0 < n → W ≤ w → P < n/w^3 →
      T=n*bandLevel p q s a b r ℓ → H ≤ n/w^2 → |Z-n*r| ≤ D*n/w →
      T-n/w^2-H ≤ t → t ≤ T-n/w^2 → |(k.val:ℝ)-Z| ≤ √((n:ℝ)*w) →
      stripSourceCost n p q c s w t (T-n/w^2) k ≤ n*J+E →
      C * (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*J) ≤ arcEnvelope n p q c s w t (T-n/w^2) k := by
  obtain ⟨δ,W,P,hδ,hW,hP,hdom⟩ := strip_source_domain (D:=D) hp hp' hq hq' hc hs huv h
  obtain ⟨_,_,hB⟩ := arc_constants (D:=D) hp hp' hq hq' hc hs huv h
  have hK := (spin_slope_pos hp hp').trans_le (le_max_left (spinSlope p) (spinSlope q))
  have hB' := div_pos hB hK
  refine ⟨exp (-E)/√(arcBand p q r u v a b (D+1)/max (spinSlope p) (spinSlope q)),
    W,P,by positivity,hW,hP,?_⟩
  intro n w H T Z t J k hn hw hsize hT hH hZ ht ht' hk hcost
  obtain ⟨hl,hr,hz,he,ho⟩ := hdom k hn hw hsize hZ hk
  have hw' := zero_lt_one.trans_le (hW.trans hw)
  have hdiv : (n:ℝ)*(1/w^2)=n/w^2 := by ring
  have hm : (0:ℝ) ≤ δ*(√((a+b)/4))^3*(n/w^3) := by positivity
  have hh : (0:ℝ) ≤ n/w^2 := by positivity
  obtain ⟨hh',_,hd,_,hb,_⟩ := arc_phase (L:=1) (f:=T-n/w^2) (t:=t)
    k hp hp' hq hq' hc hs huv h hn hδ (hW.trans hw) one_pos hl hr hz he ho hm
      (by linarith only [ht',hT,hdiv]) (by linarith only [ht,hH,hT,hdiv])
      (by linarith only [hT,hdiv]) (by linarith only [hT,hdiv,hh])
  rw [mul_assoc,mul_comm (max _ _)] at hb
  exact strip_source_scale (by positivity) hh'
    (by exact_mod_cast (Nat.sub_le n (2*k.val))) hw' hB' hd
    ((le_div_iff₀ hK).mpr hb) hcost

end QuantumCommon
