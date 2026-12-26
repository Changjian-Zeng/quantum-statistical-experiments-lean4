import QuantumCommon.PhaseLogBounds

noncomputable section
namespace QuantumCommon
open Real

variable {c s a : ℝ}

theorem phase_slope_x_uniform (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ x y : ℝ, (x,y) ∈ phaseRegion c s a →
      l*√(phaseDeficit c s x y) ≤ -phaseSlopeX c s x y ∧
      -phaseSlopeX c s x y ≤ u*√(phaseDeficit c s x y) := by
  let N (p : ℝ × ℝ) := (phaseRoot c s p.1 p.2)^2*(1-p.1)
  let K (p : ℝ × ℝ) := phaseRoot c s p.1 p.2 * √(phaseOffset c s p.1 p.2) / (c*s)
  let T (p : ℝ × ℝ) := √(phaseDeficit c s p.1 p.2)
  have hh := phase_ratio_uniform (N := N) (P := Prod.fst) (K := K) (T := T)
    (phase_region_compact c s a)
  have hf : ∀ p ∈ phaseRegion c s a, ContinuousAt N p ∧ ContinuousAt Prod.fst p ∧ ContinuousAt K p := by
    intro p hp
    have hr := phase_root_continuous hc hs ha hp
    unfold N K phaseOffset phaseDeficit
    exact ⟨by fun_prop,continuousAt_fst,by fun_prop⟩
  suffices hz : ∀ p ∈ phaseRegion c s a, 0 < N p ∧ 0 < p.1 ∧ 0 < K p ∧ 0 ≤ T p ∧
      p.1 - N p = T p * K p by
    obtain ⟨l,u,hl,hu,hb⟩ := hh hf hz
    exact ⟨l,u,hl,hu,fun x y => hb (x,y)⟩
  rintro ⟨x,y⟩ hp
  obtain ⟨ho,_,hr,_⟩ := phase_region_root hc hs ha hp
  obtain ⟨hx,hx',_⟩ := phase_region_interior ha hp
  dsimp only [N,K,T]
  refine ⟨by positivity,hx,by positivity,sqrt_nonneg _,?_⟩
  rw [← mul_div_assoc, eq_div_iff (mul_pos hc hs).ne']
  linear_combination (phase_root_equations hc hs ha hp).2

theorem phase_slope_y_uniform (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ x y : ℝ, (x,y) ∈ phaseRegion c s a →
      l*√(phaseDeficit c s x y) ≤ -phaseSlopeY c s x y ∧
      -phaseSlopeY c s x y ≤ u*√(phaseDeficit c s x y) := by
  let N (p : ℝ × ℝ) := (c+s*phaseRoot c s p.1 p.2)^2*p.2
  let P (p : ℝ × ℝ) := (s-c*phaseRoot c s p.1 p.2)^2*(1-p.2)
  let K (p : ℝ × ℝ) := (c+s*phaseRoot c s p.1 p.2)*(s-c*phaseRoot c s p.1 p.2) *
    √(phaseOffset c s p.1 p.2) / (c*s)
  let T (p : ℝ × ℝ) := √(phaseDeficit c s p.1 p.2)
  have hh := phase_ratio_uniform (N := N) (P := P) (K := K) (T := T) (phase_region_compact c s a)
  have hf : ∀ p ∈ phaseRegion c s a, ContinuousAt N p ∧ ContinuousAt P p ∧ ContinuousAt K p := by
    intro p hp
    have hr := phase_root_continuous hc hs ha hp
    unfold N P K phaseOffset phaseDeficit
    exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  suffices hz : ∀ p ∈ phaseRegion c s a, 0 < N p ∧ 0 < P p ∧ 0 < K p ∧ 0 ≤ T p ∧
      P p - N p = T p * K p by
    obtain ⟨l,u,hl,hu,hb⟩ := hh hf hz
    exact ⟨l,u,hl,hu,fun x y => hb (x,y)⟩
  rintro ⟨x,y⟩ hp
  obtain ⟨ho,_,hr,h₁,h₂⟩ := phase_region_root hc hs ha hp
  obtain ⟨_,_,hy,hy'⟩ := phase_region_interior ha hp
  dsimp only [N,P,K,T]
  refine ⟨by positivity,by positivity,by positivity,sqrt_nonneg _,?_⟩
  rw [← mul_div_assoc, eq_div_iff (mul_pos hc hs).ne']
  apply mul_left_cancel₀ hr.ne'
  linear_combination c*s*phase_dual_gap hc hs hu ha hp +
    (c+s*phaseRoot c s x y)*(s-c*phaseRoot c s x y)*(phase_root_equations hc hs ha hp).2

end QuantumCommon
