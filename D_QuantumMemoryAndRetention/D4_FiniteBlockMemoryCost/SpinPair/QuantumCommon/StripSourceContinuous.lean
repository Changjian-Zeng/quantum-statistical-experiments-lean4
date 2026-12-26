import QuantumCommon.StripSourceOffset

noncomputable section
namespace QuantumCommon
open Real

variable {p q c s u v ℓ a b r D : ℝ}

set_option maxHeartbeats 1200000 in
theorem strip_source_continuous {E : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) :
    ∃ C W P : ℝ, 0 < C ∧ 1 ≤ W ∧ 1 ≤ P ∧
    ∀ {n : ℕ} {w H T Z t J : ℝ} (k : Fin (n/2+1)), 0 < n → W ≤ w → P < n/w^3 →
      T=n*bandLevel p q s a b r ℓ → H ≤ n/w^2 → |Z-n*r| ≤ D*n/w →
      T-n/w^2-H ≤ t → t ≤ T-n/w^2 → |(k.val:ℝ)-Z| ≤ √((n:ℝ)*w) →
      n*stripCost p q c s (k.val/n) (t/n) ((T-n/w^2)/n) ≤ n*J+E →
      C * (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*J) ≤ arcEnvelope n p q c s w t (T-n/w^2) k := by
  obtain ⟨δ,W,P,hδ,hW,hP,hdom⟩ := strip_source_domain (D:=D) hp hp' hq hq' hc hs huv h
  obtain ⟨U,d,Y,hU,hd,_,hreg⟩ := strip_source_regular (D:=D+1) hp hp' hq hq' hc hs huv h
  obtain ⟨C,X,Q,hC,hX,hQ,hamp⟩ := strip_source_window
    (D:=D) (E:=E+2*U*|sourceOffset δ|) hp hp' hq hq' hc hs huv h
  refine ⟨C,max W (max X Y),max P Q,hC,hW.trans (le_max_left _ _),hP.trans (le_max_left _ _),?_⟩
  intro n w H T Z t J k hn hw hsize hT hH hZ ht ht' hk hcost
  simp only [max_le_iff] at hw
  obtain ⟨hp₁,hp₂⟩ := max_lt_iff.mp hsize
  obtain ⟨hl,hr,hz,_,ho⟩ := hdom k hn hw.1 hp₁ hZ hk
  have hw' := hW.trans hw.1
  have hw₀ := zero_lt_one.trans_le hw'
  have hdiv : (n:ℝ)*(1/w^2)=n/w^2 := by ring
  have hh : (0:ℝ) ≤ n/w^2 := by positivity
  have ho' := strip_source_offset (t:=t) (f:=T-n/w^2) k hp hp' hq hq' hn hw₀ hδ hl hr ho
    (by linarith only [ht',hT,hdiv]) (by linarith only [ht,hH,hT,hdiv])
    (by linarith only [hT,hdiv]) (by linarith only [hT,hdiv,hh]) hU hd (hreg hw.2.2 hz)
  have hk' : 2*U*sourceOffset δ/w ≤ 2*U*|sourceOffset δ| :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
      hw₀.le).trans (div_le_self (by positivity) hw')
  apply hamp k hn hw.2.1 hp₂ hT hH hZ ht ht' hk
  linarith only [(abs_le.mp ho').2,hcost,hk']

end QuantumCommon
