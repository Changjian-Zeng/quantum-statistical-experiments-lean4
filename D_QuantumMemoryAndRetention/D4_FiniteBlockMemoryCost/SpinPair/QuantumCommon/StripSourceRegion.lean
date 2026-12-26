import QuantumCommon.StripCost
import QuantumCommon.StripDomain
import QuantumCommon.ArcThreshold

noncomputable section
namespace QuantumCommon
open Real

variable {p q c s u v ℓ a b r D : ℝ}

set_option maxHeartbeats 900000 in
theorem strip_source_region
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) :
    ∃ η A B W : ℝ, 0 < η ∧ 0 < A ∧ 0 < B ∧ 1 ≤ W ∧
    ∀ {w z t f : ℝ}, W ≤ w → |z-r| ≤ D/w →
      stripZone (bandLevel p q s a b r ℓ) w t →
      stripZone (bandLevel p q s a b r ℓ) w f →
      0 < z ∧ z < 1/2 ∧
      (arcCut p z t,arcCut q z f) ∈ phaseRegion c s η ∧
      0 < phaseDeficit c s (arcCut p z t) (arcCut q z f) ∧
      A/w ≤ √(phaseDeficit c s (arcCut p z t) (arcCut q z f)) ∧
      √(phaseDeficit c s (arcCut p z t) (arcCut q z f)) ≤ B/w := by
  obtain ⟨hη,hε,_⟩ := arc_constants (D:=D) hp hp' hq hq' hc hs huv h
  have h₀ := h
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',_⟩ := h₀
  have hA : 0 < (a+b)/4 := by positivity
  have hB := arc_upper_pos hr hr' ha hb p u v
  let ε := arcRange p q c s u v r
  refine ⟨2*arcDepth c s u v,√((a+b)/4),√(arcUpper p r u v a b*(1+D^2)),
    max 1 (2*(1+D)/ε+1),by positivity,by positivity,by positivity,le_max_left _ _,?_⟩
  intro w z t f hw hz ht hf
  obtain ⟨hw₁,hw₂⟩ := max_le_iff.mp hw
  have hw' : 0 < w := zero_lt_one.trans_le hw₁
  have he : 2*(1+D) < ε*w := by
    rw [mul_comm ε w]
    exact (div_lt_iff₀ (show 0 < ε from hε)).mp ((lt_add_one _).trans_le hw₂)
  have hh := arc_width_near hw₁ hz he
  have hd : 0 < 1/w^2 := by positivity
  obtain ⟨hz₁,hz₂,_⟩ := (arc_quadratic hp hp' hq hq' hc hs huv h).2.2.2
    _ _ _ _ hd.le ((le_mul_of_one_le_left (add_nonneg hd.le (abs_nonneg _)) (by norm_num : (1:ℝ) ≤ 2)).trans_lt hh) ht.1 ht.2 hf.1 hf.2
  obtain ⟨hreg,hl,hu⟩ := arc_in_region hp hp' hq hq' hc hs huv h hd hh ht.1 ht.2 hf.1 hf.2
  have hd' : 0 < phaseDeficit c s (arcCut p z t) (arcCut q z f) :=
    lt_of_lt_of_le (by positivity) hl
  refine ⟨hz₁,hz₂,hreg,hd',?_,?_⟩
  · apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [div_pow,sq_sqrt hd'.le,sq_sqrt hA.le]
    rw [show (a+b)/4/w^2=(a+b)/4*(1/w^2) by ring]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hA.le).trans hl
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hd'.le,div_pow,sq_sqrt (by positivity),le_div_iff₀ (by positivity)]
    have ht' := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs,div_pow,le_div_iff₀ (by positivity)] at ht'
    have hh' := mul_le_mul_of_nonneg_right hu (sq_nonneg w)
    rw [show arcUpper p r u v a b*(1/w^2+(z-r)^2)*w^2 =
        arcUpper p r u v a b*(1+(z-r)^2*w^2) by field_simp] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_left (add_le_add_right ht' _) hB.le)

end QuantumCommon
