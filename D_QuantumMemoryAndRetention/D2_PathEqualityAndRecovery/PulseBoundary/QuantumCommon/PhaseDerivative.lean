import QuantumCommon.PhaseSlopes

noncomputable section
namespace QuantumCommon
open Real

variable {c s a x y t u v : ℝ}

private theorem entropy_path {f : ℝ → ℝ} (hf : HasDerivAt f u t)
    (h₀ : 0 < f t) (h₁ : 0 < 1-f t) :
    HasDerivAt (fun z => phaseEntropy (f z)) (u * (log (1-f t) - log (f t))) t := by
  have hh := ((hf.neg).mul (hf.log h₀.ne')).sub
    ((hf.const_sub 1).mul ((hf.const_sub 1).log h₁.ne'))
  convert hh using 1
  · rfl
  · rw [Pi.neg_apply]
    field_simp
    ring

theorem phase_root_continuous (hc : 0 < c) (hs : 0 < s) (ha : 0 < a)
    {p : ℝ × ℝ} (hp : p ∈ phaseRegion c s a) :
    ContinuousAt (fun q : ℝ × ℝ => phaseRoot c s q.1 q.2) p := by
  have hd := (phase_region_root hc hs ha (x := p.1) (y := p.2) hp).2.1
  unfold phaseRoot
  refine ContinuousAt.div₀ ?_ ?_ ?_
  · fun_prop
  · unfold phaseOffset phaseDeficit; fun_prop
  · exact hd.ne'

theorem phase_rate_continuous (hc : 0 < c) (hs : 0 < s) (ha : 0 < a)
    {p : ℝ × ℝ} (hp : p ∈ phaseRegion c s a) :
    ContinuousAt (fun q : ℝ × ℝ => phaseRate c s q.1 q.2) p := by
  obtain ⟨hx,hx',hy,hy'⟩ := phase_region_interior ha (x := p.1) (y := p.2) hp
  obtain ⟨_,_,hr,h₁,h₂⟩ := phase_region_root hc hs ha (x := p.1) (y := p.2) hp
  have hR := phase_root_continuous hc hs ha hp
  dsimp only [phaseRate,phaseEntropy]
  fun_prop (disch := positivity)

private theorem root_path {f g : ℝ → ℝ} (hf : HasDerivAt f u t) (hg : HasDerivAt g v t)
    (hc : 0 < c) (hs : 0 < s) (ha : 0 < a)
    (hp : (f t,g t) ∈ phaseRegion c s a) (hd : 0 < phaseDeficit c s (f t) (g t)) :
    DifferentiableAt ℝ (fun z => phaseRoot c s (f z) (g z)) t := by
  obtain ⟨hx,hx',_,_⟩ := phase_region_interior ha hp
  obtain ⟨ho,hb,_⟩ := phase_region_root hc hs ha hp
  have hF := hf.differentiableAt
  have hG := hg.differentiableAt
  have hD : DifferentiableAt ℝ (fun z => phaseDeficit c s (f z) (g z)) t := by
    unfold phaseDeficit; fun_prop (disch := positivity)
  have hO : DifferentiableAt ℝ (fun z => phaseOffset c s (f z) (g z)) t := by
    unfold phaseOffset; fun_prop (disch := positivity)
  unfold phaseRoot
  fun_prop (disch := positivity)

theorem phase_rate_path {f g : ℝ → ℝ} (hf : HasDerivAt f u t) (hg : HasDerivAt g v t)
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
    (hp : (f t,g t) ∈ phaseRegion c s a) (hd : 0 < phaseDeficit c s (f t) (g t)) :
    HasDerivAt (fun z => phaseRate c s (f z) (g z))
      (u * phaseSlopeX c s (f t) (g t) + v * phaseSlopeY c s (f t) (g t)) t := by
  obtain ⟨hx,hx',hy,hy'⟩ := phase_region_interior ha hp
  obtain ⟨_,_,hr,h₁,h₂⟩ := phase_region_root hc hs ha hp
  obtain ⟨hX,hY⟩ := phase_slope_expansion hc hs ha hp
  have hR := (root_path hf hg hc hs ha hp hd).hasDerivAt
  have h := ((((hf.mul (hR.log hr.ne')).sub
    ((hg.const_sub 1).mul (((hR.const_mul s).const_add c).log h₁.ne'))).sub
      (hg.mul (((hR.const_mul c).const_sub s).log h₂.ne'))).sub
        (((entropy_path hg hy hy').sub (entropy_path hf hx hx')).div_const 2))
  rw [hX,hY]
  convert h using 1
  · rfl
  · linear_combination -(deriv (fun z => phaseRoot c s (f z) (g z)) t) *
      phase_critical hc hs hu ha hp

end QuantumCommon
