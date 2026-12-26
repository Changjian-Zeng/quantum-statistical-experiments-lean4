import QuantumCommon.ArcBalance

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

def arcTie (p q c s u v ℓ a b r : ℝ) : Prop :=
  0 < u ∧ u < s ∧ 0 < v ∧ u^2+v^2=1 ∧ 0 < s*v-c*u ∧
  0 < ℓ ∧ 0 < a ∧ 0 < b ∧ 0 < r ∧ r < 1/2 ∧
  a*spinSlope p=ℓ ∧ b*spinSlope q=1 ∧
  (a+b)*spinSlope r=ℓ+1-2*targetRoot s ℓ ∧
  arcEnergy p r u=arcEnergy q r (s*v-c*u) ∧
  ∀ i j : ℝ, ℓ*i^2+(s*j-c*i)^2 =
    targetRoot s ℓ*(i^2+j^2) + (a+b)*spinSlope r*(u*j-v*i)^2

theorem arc_slope_inj {r z : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (hz : 0 < z) (hz' : z < 1/2) (h : spinSlope r=spinSlope z) : r=z := by
  unfold spinSlope at h
  have he := congrArg exp h
  rw [exp_log (div_pos (by linarith) hr),exp_log (div_pos (by linarith) hz),
    div_eq_div_iff hr.ne' hz.ne'] at he
  nlinarith

set_option maxHeartbeats 1000000 in
theorem arc_witness {p q c s : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (h : c^2+s^2=1) :
    ∃ u v ℓ : ℝ, 0 < ℓ ∧ ∀ a b r : ℝ, 0 < a → 0 < b → 0 < r → r < 1/2 →
      a*spinSlope p=ℓ → b*spinSlope q=1 →
      (a+b)*spinSlope r=ℓ+1-2*targetRoot s ℓ → arcTie p q c s u v ℓ a b r := by
  obtain ⟨u,hu,hu',he⟩ := arc_balance hp hp' hq hq' hc hs h
  let v := √(1-u^2)
  obtain ⟨hv,_,ht,hw'⟩ := arc_range hc hs h hu.le hu'.le
  have hw := hw' hu'
  have hv' : u^2+v^2=1 := by
    unfold v
    rw [sq_sqrt (by nlinarith : 0 ≤ 1-u^2)]
    ring
  let ℓ := arcOpp c s u * arcAlong c s u / (u*v)
  let D := s*c/(u*v)
  have huv : 0 < u*v := mul_pos hu hv
  have hℓ : 0 < ℓ := div_pos (mul_pos hw ht) huv
  have hD : 0 < D := div_pos (mul_pos hs hc) huv
  have ht' : ℓ*(u*v)=arcOpp c s u * arcAlong c s u := div_mul_cancel₀ _ huv.ne'
  have hd : D*(u*v)=s*c := div_mul_cancel₀ _ huv.ne'
  obtain ⟨htr,_,_,hang⟩ := arc_spectrum h hv' ht' huv hd hD
  refine ⟨u,v,ℓ,hℓ,?_⟩
  intro a b r ha hb hr hr' h₁ h₂ hz
  have h₃ := spin_slope_pos hp hp'
  have h₄ := spin_slope_pos hq hq'
  have hden : arcDen p q c s u=(a+b)*spinSlope p*spinSlope q*(u*v) := by
    change spinSlope p*u*v + spinSlope q*arcOpp c s u*arcAlong c s u=_
    rw [mul_assoc (spinSlope q),← ht']
    linear_combination -spinSlope q*u*v*h₁ - spinSlope p*u*v*h₂
  obtain ⟨hi,hi',hsite⟩ := arc_site hp hp' hq hq' hc hs h hu.le hu'.le
  have heq : r = arcSite p q c s u := by
    apply arc_slope_inj hr hr' hi hi'
    rw [hsite,arcRate,hden,eq_div_iff (by positivity),mul_assoc _ s c,← hd]
    rw [htr] at hz
    rw [← hz]
    ring
  refine ⟨hu,hu',hv,hv',hw,hℓ,ha,hb,hr,hr',h₁,h₂,hz,?_,?_⟩
  · rw [heq]
    exact he
  · rw [hz,htr]
    exact hang

end QuantumCommon
