import QuantumCommon.PhaseSaddle

noncomputable section
namespace QuantumCommon
open Real

def phaseDeficit (c s x y : ℝ) : ℝ :=
  (s * √(1-x) - c * √x)^2 - y

def phaseOffset (c s x y : ℝ) : ℝ :=
  phaseDeficit c s x y + 4*c*s*√x*√(1-x)

def phaseRoot (c s x y : ℝ) : ℝ :=
  2 * (c*s*x) / (phaseDeficit c s x y + 2*c*s*√x*√(1-x) +
    √(phaseDeficit c s x y * phaseOffset c s x y))

def phaseProfile (c s x y : ℝ) : ℝ :=
  let r := phaseRoot c s x y
  r * √(phaseOffset c s x y) / ((c+s*r)*(s-c*r))

def phaseErrorScale (c s x y : ℝ) : ℝ :=
  let r := phaseRoot c s x y
  (1-y) * phaseCubic (s*r/(c+s*r)) + y * phaseCubic (-(c*r)/(s-c*r))

def phaseEntropy (x : ℝ) : ℝ := -x*log x - (1-x)*log (1-x)

def phaseRate (c s x y : ℝ) : ℝ :=
  let r := phaseRoot c s x y
  x * log r - (1-y)*log (c+s*r) - y*log (s-c*r) -
    (phaseEntropy y - phaseEntropy x)/2

def phaseRegion (c s a : ℝ) : Set (ℝ × ℝ) :=
  ((Set.Icc a (1-a)) ×ˢ (Set.Icc a (1-a))) ∩
    {p | c * √p.1 ≤ s * √(1-p.1)} ∩ {p | 0 ≤ phaseDeficit c s p.1 p.2}

theorem phase_region_compact (c s a : ℝ) : IsCompact (phaseRegion c s a) := by
  unfold phaseRegion
  exact ((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (by fun_prop) (by fun_prop))).inter_right
    (isClosed_le continuous_const (by unfold phaseDeficit; fun_prop))

variable {c s a x y : ℝ}

theorem phase_region_root (hc : 0 < c) (hs : 0 < s) (ha : 0 < a)
    (hp : (x,y) ∈ phaseRegion c s a) :
    0 < phaseOffset c s x y ∧
    0 < phaseDeficit c s x y + 2*c*s*√x*√(1-x) + √(phaseDeficit c s x y * phaseOffset c s x y) ∧
    0 < phaseRoot c s x y ∧ 0 < c+s*phaseRoot c s x y ∧ 0 < s-c*phaseRoot c s x y := by
  obtain ⟨⟨⟨⟨hx,hx'⟩,⟨hy,_⟩⟩,hg⟩,hd⟩ := hp
  change c * √x ≤ s * √(1-x) at hg
  change 0 ≤ phaseDeficit c s x y at hd
  change a ≤ x at hx
  change a ≤ y at hy
  change x ≤ 1-a at hx'
  have hx₀ := ha.trans_le hx
  have hx₁ : 0 < 1-x := by linarith
  have hxy : c * √x < s * √(1-x) := by
    refine hg.lt_of_ne (fun he => ?_)
    rw [phaseDeficit, he, sub_self, zero_pow (by decide : 2 ≠ 0)] at hd
    linarith
  let T := phaseDeficit c s x y + 2*c*s*√x*√(1-x) + √(phaseDeficit c s x y * phaseOffset c s x y)
  have hT : 0 < T := by unfold T; positivity
  have hr : 0 < phaseRoot c s x y := div_pos (by positivity) hT
  refine ⟨by unfold phaseOffset; positivity,hT,hr,by positivity,sub_pos.mpr ?_⟩
  have hr' : phaseRoot c s x y * √(1-x) ≤ √x := by
    apply (mul_le_mul_iff_left₀ hT).mp
    rw [mul_right_comm, show phaseRoot c s x y * T = 2 * (c*s*x) from div_mul_cancel₀ _ hT.ne']
    calc
      _ = √x * (2*c*s*√x*√(1-x)) := by
        linear_combination -2*c*s*√(1-x)*Real.sq_sqrt hx₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        unfold T
        linarith only [hd, Real.sqrt_nonneg (phaseDeficit c s x y * phaseOffset c s x y)]) (Real.sqrt_nonneg _)
  apply (mul_lt_mul_iff_left₀ (Real.sqrt_pos.mpr hx₁)).mp
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hr' hc.le).trans_lt hxy

end QuantumCommon
