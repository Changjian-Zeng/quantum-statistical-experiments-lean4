import QuantumCommon.PhaseGeometry

noncomputable section
namespace QuantumCommon
open Real

def phaseSlopeX (c s x y : ℝ) : ℝ :=
  log ((phaseRoot c s x y)^2*(1-x)/x) / 2

def phaseSlopeY (c s x y : ℝ) : ℝ :=
  let r := phaseRoot c s x y
  log ((c+s*r)^2*y / ((s-c*r)^2*(1-y))) / 2

variable {c s x y a : ℝ}

theorem phase_region_interior (ha : 0 < a) (hp : (x,y) ∈ phaseRegion c s a) :
    0 < x ∧ 0 < 1-x ∧ 0 < y ∧ 0 < 1-y := by
  have hx : x ≤ 1-a := hp.1.1.1.2
  have hy : y ≤ 1-a := hp.1.1.2.2
  exact ⟨ha.trans_le hp.1.1.1.1,by linarith,ha.trans_le hp.1.1.2.1,by linarith⟩

theorem phase_slope_expansion (hc : 0 < c) (hs : 0 < s) (ha : 0 < a)
    (hp : (x,y) ∈ phaseRegion c s a) :
    let r := phaseRoot c s x y
    phaseSlopeX c s x y = log r + (log (1-x)-log x)/2 ∧
    phaseSlopeY c s x y = log (c+s*r) - log (s-c*r) - (log (1-y)-log y)/2 := by
  intro r
  obtain ⟨hx,hx',hy,hy'⟩ := phase_region_interior ha hp
  obtain ⟨_,_,hr,h₁,h₂⟩ := phase_region_root hc hs ha hp
  dsimp only [phaseSlopeX,phaseSlopeY,r]
  rw [log_div (by positivity) hx.ne', log_mul (by positivity) hx'.ne', log_pow,
    log_div (by positivity) (by positivity), log_mul (by positivity) hy.ne',
    log_mul (by positivity) hy'.ne', log_pow, log_pow]
  constructor <;> ring

theorem phase_rate_decompose (hc : 0 < c) (hs : 0 < s) (ha : 0 < a)
    (hp : (x,y) ∈ phaseRegion c s a) :
    phaseRate c s x y = x * phaseSlopeX c s x y + y * phaseSlopeY c s x y -
      log (1-x)/2 + log (1-y)/2 - log (c+s*phaseRoot c s x y) := by
  obtain ⟨h₁,h₂⟩ := phase_slope_expansion hc hs ha hp
  rw [h₁,h₂,phaseRate,phaseEntropy,phaseEntropy]
  ring

theorem phase_rate_contact (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (ha : 0 < a) (hp : (x,y) ∈ phaseRegion c s a) (hd : phaseDeficit c s x y = 0) :
    phaseRate c s x y = 0 := by
  let r := phaseRoot c s x y
  obtain ⟨hx,hx',hy,hy'⟩ := phase_region_interior ha hp
  obtain ⟨_,_,hr,h₁,h₂⟩ := phase_region_root hc hs ha hp
  have he := (phase_root_equations hc hs ha hp).2
  rw [hd,Real.sqrt_zero,mul_zero,zero_mul] at he
  have hex : r^2*(1-x) = x := (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_pos hc hs).ne')).symm
  have hf := phase_dual_gap hc hs hu ha hp
  dsimp only at hf
  rw [hex, sub_self, mul_zero] at hf
  have hey : (c+s*r)^2*y = (s-c*r)^2*(1-y) := by
    rw [mul_comm _ y, mul_comm _ (1-y)]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hr.ne')).symm
  have ha' : (c+s*r)^2 * (1-x) = 1-y := by
    have ht : (c+s*r)^2 + (s-c*r)^2 = 1+r^2 := by linear_combination (1+r^2)*hu
    linear_combination (1-x)*hey + (1-x)*(1-y)*ht + (1-y)*hex
  have hl := congrArg log ha'
  rw [log_mul (by unfold r; positivity) hx'.ne',log_pow] at hl
  rw [phase_rate_decompose hc hs ha hp,phaseSlopeX,phaseSlopeY]
  rw [hex,hey,div_self hx.ne',div_self (by unfold r; positivity),log_one]
  unfold r at hl
  push_cast at hl
  linarith

end QuantumCommon
