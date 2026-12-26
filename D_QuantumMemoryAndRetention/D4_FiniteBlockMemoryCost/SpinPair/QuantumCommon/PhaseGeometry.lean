import QuantumCommon.PhaseProfile

noncomputable section
namespace QuantumCommon
open Real

variable {c s a x y : ℝ}

theorem phase_root_equations (hc : 0 < c) (hs : 0 < s) (ha : 0 < a)
    (hp : (x,y) ∈ phaseRegion c s a) :
    let r := phaseRoot c s x y
    let b := s^2-y-(s^2-c^2)*x
    c*s*(1-x)*r^2 + c*s*x = b*r ∧
    c*s*(x - r^2*(1-x)) = r * √(phaseDeficit c s x y) * √(phaseOffset c s x y) := by
  intro r b
  have hx : 0 < x := ha.trans_le hp.1.1.1.1
  have hx' : 0 < 1-x := by
    have h : x ≤ 1-a := hp.1.1.1.2
    linarith
  have hd : 0 ≤ phaseDeficit c s x y := hp.2
  obtain ⟨ho,hn,_⟩ := phase_region_root hc hs ha hp
  let d := √(phaseDeficit c s x y * phaseOffset c s x y)
  have hb : b = phaseDeficit c s x y + 2*c*s*√x*√(1-x) := by
    unfold b phaseDeficit
    linear_combination -s^2 * Real.sq_sqrt hx'.le - c^2 * Real.sq_sqrt hx.le
  have hD : d^2 = b^2 - 4 * (c*s*(1-x)) * (c*s*x) := by
    unfold d
    rw [Real.sq_sqrt (mul_nonneg hd ho.le),hb,phaseOffset]
    linear_combination -4*(c*s)^2 * x * Real.sq_sqrt hx'.le -
      4*(c*s)^2 * (√(1-x))^2 * Real.sq_sqrt hx.le
  have hN : 0 < b+d := by rw [hb]; exact hn
  have h₁ : r * (b+d) = 2 * (c*s*x) := by
    rw [hb]; exact div_mul_cancel₀ _ hn.ne'
  have h₂ : b - 2*(c*s*(1-x))*r = d := by
    apply mul_right_cancel₀ hN.ne'
    linear_combination -hD - 2*(c*s*(1-x))*h₁
  constructor
  · linear_combination -h₁/2 - r*h₂/2
  · rw [mul_assoc r, ← Real.sqrt_mul hd]
    change c*s*(x-r^2*(1-x)) = r*d
    linear_combination -h₁/2 + r*h₂/2

theorem phase_critical (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
    (hp : (x,y) ∈ phaseRegion c s a) :
    let r := phaseRoot c s x y
    x/r - (1-y)*s/(c+s*r) + y*c/(s-c*r) = 0 := by
  intro r
  obtain ⟨_,_,hr,h₁,h₂⟩ := phase_region_root hc hs ha hp
  have hq := (phase_root_equations hc hs ha hp).1
  unfold r
  rw [← eq_neg_iff_add_eq_zero, ← neg_div, eq_div_iff h₂.ne', sub_mul, div_mul_eq_mul_div,
    div_mul_eq_mul_div]
  field_simp
  linear_combination hq + y*phaseRoot c s x y*hu

theorem phase_dual_gap (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
    (hp : (x,y) ∈ phaseRegion c s a) :
    let r := phaseRoot c s x y
    r * ((1-y)*(s-c*r)^2 - y*(c+s*r)^2) =
    (c+s*r)*(s-c*r)*(x-r^2*(1-x)) := by
  intro r
  have hq : c*s*(1-x)*r^2 + c*s*x = (s^2-y-(s^2-c^2)*x)*r :=
    (phase_root_equations hc hs ha hp).1
  linear_combination -(1+r^2)*hq - y*r*(1+r^2)*hu

end QuantumCommon
