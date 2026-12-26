import QuantumCommon.ArcTie

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}

set_option maxHeartbeats 1000000 in
theorem arc_identity (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) (hz : 0 < z) (hz' : z < 1)
    (hi : i^2+j^2=1) :
    a * arcEnergy p z i + b * arcEnergy q z (s*j-c*i) =
    (a+b) * (bandLevel p q s a b r ℓ + spinDiv z r +
      (1-2*z)*spinSlope r*(u*j-v*i)^2) := by
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',h₁,h₂,h₃,_,hh⟩ := h
  have hg := hh i j
  rw [hi,mul_one] at hg
  unfold arcEnergy bandLevel
  rw [arc_div_shift hz hz' hp (by linarith) hr (by linarith),
      arc_div_shift hz hz' hq (by linarith) hr (by linarith),
      mul_add (a+b), mul_add (a+b),mul_div_cancel₀ _ (add_pos ha hb).ne']
  unfold sourceLine
  linear_combination (z+(1-2*z)*i^2)*h₁ + (z+(1-2*z)*(s*j-c*i)^2)*h₂ -
    z*h₃ + (1-2*z)*hg

theorem arc_level (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) :
    arcEnergy p r u = bandLevel p q s a b r ℓ ∧
    arcEnergy q r (s*v-c*u) = bandLevel p q s a b r ℓ ∧ 0 < bandLevel p q s a b r ℓ := by
  have h0 := h
  obtain ⟨hu,_,_,hv,_,_,ha,hb,hr,hr',_,_,_,he,_⟩ := h
  have ht := arc_identity hp hp' hq hq' h0 hr (by linarith) hv
  have hd : spinDiv r r=0 := by
    unfold spinDiv
    rw [div_self hr.ne',div_self (by linarith : 1-r ≠ 0),log_one]
    ring
  rw [← he,hd,show u*v-v*u=0 by ring] at ht
  have hx : arcEnergy p r u=bandLevel p q s a b r ℓ := by
    apply mul_left_cancel₀ (add_pos ha hb).ne'
    linear_combination ht
  exact ⟨hx,he.symm.trans hx,(arc_energy_pos hr hr' hp hp' hu).trans_eq hx⟩

end QuantumCommon
