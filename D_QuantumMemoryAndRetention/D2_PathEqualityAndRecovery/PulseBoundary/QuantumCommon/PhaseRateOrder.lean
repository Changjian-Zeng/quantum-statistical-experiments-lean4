import QuantumCommon.PhaseGradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace QuantumCommon
open Real

variable {c s a x y : ℝ}

private theorem phase_segment (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (ha : 0 < a) (hp : (x,y) ∈ phaseRegion c s a) :
    ∀ z ∈ Set.Icc y ((s*√(1-x)-c*√x)^2), (x,z) ∈ phaseRegion c s (min a (c^2)) := by
  intro z hz
  obtain ⟨hx,hx',_,_⟩ := phase_region_interior ha hp
  have h₁ : s*√(1-x)-c*√x ≤ s := by
    have hr : √(1-x) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by linarith⟩
    exact (sub_le_self _ (by positivity)).trans (mul_le_of_le_one_right hs.le hr)
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr (show c*√x ≤ s*√(1-x) from hp.1.2)) h₁ 2
  have hm := min_le_left a (c^2)
  have hl : x ≤ 1-a := hp.1.1.1.2
  have hy : a ≤ y := hp.1.1.2.1
  have hz' : z ≤ 1-min a (c^2) :=
    (hz.2.trans h₂).trans (by linarith [min_le_right a (c^2)])
  exact ⟨⟨⟨⟨hm.trans hp.1.1.1.1,hl.trans (sub_le_sub_left hm 1)⟩,
    ⟨hm.trans (hy.trans hz.1),hz'⟩⟩,hp.1.2⟩,sub_nonneg.mpr hz.2⟩

private theorem phase_cube_derivative {b t : ℝ} (ht : t < b) :
    HasDerivAt (fun z => (√(b-z))^3) (-(3/2)*√(b-t)) t := by
  have hh := (((hasDerivAt_id' t).const_sub b).sqrt (sub_pos.mpr ht).ne').pow 3
  convert hh using 1
  have hr := sqrt_pos.mpr (sub_pos.mpr ht)
  norm_num
  field_simp

theorem phase_rate_uniform (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ x y : ℝ, (x,y) ∈ phaseRegion c s a →
      l * (√(phaseDeficit c s x y))^3 ≤ phaseRate c s x y ∧
      phaseRate c s x y ≤ u * (√(phaseDeficit c s x y))^3 := by
  have ha' : 0 < min a (c^2) := by positivity
  obtain ⟨l,u,hl,hu',hb⟩ := phase_slope_y_uniform hc hs hu ha'
  refine ⟨2*l/3,2*u/3,by positivity,by positivity,fun x y hp => ?_⟩
  rcases (show 0 ≤ phaseDeficit c s x y from hp.2).eq_or_lt with h | hd
  · rw [phase_rate_contact hc hs hu ha hp h.symm,← h]; simp
  let b := (s*√(1-x)-c*√x)^2
  have hy : y < b := sub_pos.mp hd
  have hg := phase_segment hc hs hu ha hp
  have hf : ContinuousOn (phaseRate c s x) (Set.Icc y b) := by
    intro z hz
    exact ((phase_rate_continuous hc hs ha' (hg z hz)).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hf' (z : ℝ) (hz : z ∈ Set.Ioo y b) : HasDerivAt (phaseRate c s x) (phaseSlopeY c s x z) z := by
    have h := phase_rate_path (hasDerivAt_const z x) (hasDerivAt_id' z) hc hs hu ha'
      (hg z ⟨hz.1.le,hz.2.le⟩) (sub_pos.mpr hz.2)
    simpa only [zero_mul,zero_add,one_mul] using h
  obtain ⟨z,hz,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (phaseRate c s x) (phaseSlopeY c s x)
    hy hf hf' (fun t => (√(b-t))^3) (fun t => -(3/2)*√(b-t))
      (by fun_prop) (fun t ht => phase_cube_derivative ht.2)
  have h₀ : phaseRate c s x b = 0 :=
    phase_rate_contact hc hs hu ha' (hg b ⟨hy.le,le_rfl⟩) (sub_self b)
  rw [h₀,sub_self,Real.sqrt_zero,zero_pow (by decide : 3 ≠ 0)] at he
  obtain ⟨h₁,h₂⟩ := hb x z (hg z ⟨hz.1.le,hz.2.le⟩)
  have ht : 0 < √(b-z) := sqrt_pos.mpr (sub_pos.mpr hz.2)
  have hne : 0 ≤ (√(b-y))^3 := by positivity
  change l*√(b-z) ≤ _ at h₁
  change _ ≤ u*√(b-z) at h₂
  change 2*l/3 * (√(b-y))^3 ≤ _ ∧ _ ≤ 2*u/3 * (√(b-y))^3
  constructor
  · apply (mul_le_mul_iff_left₀ ht).mp
    linarith only [he, mul_le_mul_of_nonneg_right h₁ hne]
  · apply (mul_le_mul_iff_left₀ ht).mp
    linarith only [he, mul_le_mul_of_nonneg_right h₂ hne]

end QuantumCommon
