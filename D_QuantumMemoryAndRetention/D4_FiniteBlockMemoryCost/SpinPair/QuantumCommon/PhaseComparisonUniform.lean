import QuantumCommon.PhaseExponential
import QuantumCommon.PhaseUniform
import QuantumCommon.PhaseThreshold

noncomputable section
namespace QuantumCommon
open Real

private theorem phase_ratio_compare {a b l u x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) (hz : l ≤ z) (hz' : z ≤ u) :
    √(a/b) / √u ≤ √(y/x) / √z ∧ √(y/x) / √z ≤ √(b/a) / √l := by
  have hx' := ha.trans_le hx.1
  have hy' := ha.trans_le hy.1
  have hz₀ := hl.trans_le hz
  exact ⟨div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt (div_le_div₀ hy'.le hy.1 hx' hx.2))
    (sqrt_pos.mpr hz₀) (sqrt_le_sqrt hz'),
    div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt (div_le_div₀ hb.le hy.2 ha hx.1))
      (sqrt_pos.mpr hl) (sqrt_le_sqrt hz)⟩

private theorem phase_interior {a : ℝ} {h i : ℕ} (ha : 0 < a) (hh : 0 < h)
    (hx : (i:ℝ)/h ∈ Set.Icc a (1-a)) :
    0 < i ∧ i < h ∧ spinLower 1 ≤ phaseMass h i ∧ phaseMass h i ≤ spinUpper a := by
  have hp : 0 < (h:ℝ) := by positivity
  have hi₀ : 0 < i := by
    have ht := (lt_div_iff₀ hp).mp (ha.trans_le hx.1)
    rw [zero_mul] at ht
    exact_mod_cast ht
  have hi : i < h := by
    have ht := (div_lt_one hp).mp (hx.2.trans_lt (by linarith : 1-a < 1))
    exact_mod_cast ht
  exact ⟨hi₀,hi,phase_mass_range ha hi₀ hi hx.1 hx.2⟩

theorem phase_uniform {a c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a) :
    ∃ L U M : ℝ, 0 < L ∧ 0 < U ∧ 0 < M ∧ ∀ h i j : ℕ, 0 < h →
      let x := (i:ℝ)/h
      let y := (j:ℝ)/h
      (x,y) ∈ phaseRegion c s a → 0 < phaseDeficit c s x y →
      |spinEntry c s h i j| ≤ U * phaseScale c s h x y ∧
      (M ≤ h * (√(phaseDeficit c s x y))^3 →
        L * phaseScale c s h x y ≤ spinEntry c s h i j) := by
  obtain ⟨l,u,hl,hu',hb⟩ := phase_profile_uniform hc hs ha
  have hup := zero_lt_one.trans_le hu'
  have hL := spin_lower_pos (by norm_num : (0:ℝ) < 1)
  have hU := spin_upper_pos ha
  refine ⟨(1/(8*π))*(√(spinLower 1/spinUpper a)/√u),
    √(π/8)*(√(spinUpper a/spinLower 1)/√l), phaseThreshold l u,
    by positivity, by positivity, phase_threshold_pos hl hup, ?_⟩
  intro h i j hh x y hp hd
  have hhp : 0 < (h:ℝ) := by positivity
  obtain ⟨hi₀,hi,hmi⟩ := phase_interior (i := i) ha hh hp.1.1.1
  obtain ⟨hj₀,hj,hmj⟩ := phase_interior (i := j) ha hh hp.1.1.2
  obtain ⟨hf,hf',hg,hdu⟩ := hb x y hp
  have hx : (h:ℝ)*x = i := mul_div_cancel₀ _ hhp.ne'
  have hy : (h:ℝ)*y = j := mul_div_cancel₀ _ hhp.ne'
  obtain ⟨hr,h₁,h₂,hs',hv,he⟩ := phase_rescale_stationary hc hs hu hj.le hi₀ hi hx hy hp.1.2 hd
  have hscale := phase_amplitude_scale hi₀ hi hj₀ hj hr h₁ h₂ hv
  have hV : h * √(phaseDeficit c s x y) * l ≤ phaseCurvature c s (phaseRoot c s x y) h j :=
    (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq hv.symm
  have hV' := lt_of_lt_of_le (by positivity : 0 < h * √(phaseDeficit c s x y) * l) hV
  have hR : phaseRemainder c s (phaseRoot c s x y) h j ≤ h*u :=
    he.trans_le (mul_le_mul_of_nonneg_left hg hhp.le)
  have hS : 0 < phaseScale c s h x y := by unfold phaseScale; positivity
  obtain ⟨hlo,hup'⟩ := phase_ratio_compare hL hU hl hmi hmj hf hf'
  constructor
  · refine (phase_entry_bound h j i hr h₁ h₂ hV').trans ?_
    rw [mul_assoc (√(π/8))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hup' hS.le) (sqrt_nonneg _))
    rw [← hscale]
    unfold phaseAmplitude
    apply le_of_eq
    ring
  · intro hm
    obtain ⟨hw,h₃⟩ := phase_large hhp hl hup hd hdu hV hR hm
    have hb' := (phase_entry_sandwich hr h₁ h₂ hs' hV' hw h₃).1
    rw [hscale] at hb'
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo hS.le)
      (by positivity)).trans hb'

end QuantumCommon
