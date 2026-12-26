import QuantumCommon.PhaseLower

noncomputable section
namespace QuantumCommon
open Real

def phaseAmplitude (c s r : ℝ) (h j i : ℕ) : ℝ :=
  √((h.choose j:ℝ) / (h.choose i:ℝ)) * phaseHeight c s r h j / r^i /
    √(phaseCurvature c s r h j)

theorem phase_entry_sandwich {c s r : ℝ} {h j i : ℕ}
    (hr : 0 < r) (ha : 0 < c+s*r) (hb : 0 < s-c*r) (hi : phaseDrift c s r h j = i)
    (hv : 0 < phaseCurvature c s r h j)
    (hw : phaseWidth (phaseCurvature c s r h j) ≤ 1)
    (he : phaseRemainder c s r h j * phaseWidth (phaseCurvature c s r h j)^3 ≤ 1/4) :
    (1/(8*π)) * phaseAmplitude c s r h j i ≤ spinEntry c s h i j ∧
    |spinEntry c s h i j| ≤ √(π/8) * phaseAmplitude c s r h j i := by
  constructor
  · have hl := mul_le_mul_of_nonneg_left (phase_coeff_lower ha hb hi hv hw he)
      (Real.sqrt_nonneg ((h.choose j:ℝ) / (h.choose i:ℝ)))
    rw [phaseAmplitude, spinEntry]
    apply (mul_le_mul_iff_left₀ (pow_pos hr i)).mp
    rw [mul_assoc _ (spinCoeff _ _ _ _ _)]
    refine le_trans (le_of_eq ?_) hl
    field_simp
  · refine (phase_entry_bound h j i hr ha hb hv).trans_eq ?_
    unfold phaseAmplitude
    ring

theorem phase_saddle {c s : ℝ} {h j i : ℕ}
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hj : j ≤ h) (h₀ : 0 < i) (hi : i < h)
    (hx : c*√i ≤ s*√((h:ℝ)-i)) (hg : 0 < phaseGap c s h j i) :
    let r := phaseRadius c s h j i
    let V := phaseCurvature c s r h j
    let A := phaseAmplitude c s r h j i
    0 < A ∧ |spinEntry c s h i j| ≤ √(π/8) * A ∧
      (phaseWidth V ≤ 1 → phaseRemainder c s r h j * phaseWidth V^3 ≤ 1/4 →
        (1/(8*π)) * A ≤ spinEntry c s h i j) := by
  intro r V A
  obtain ⟨hr,ha,hb,hdr,_,hv⟩ := phase_stationary hc hs hu hj h₀ hi hx hg
  refine ⟨?_,?_,fun hw he => (phase_entry_sandwich hr ha hb hdr hv hw he).1⟩
  · have hH : 0 < phaseHeight c s r h j := mul_pos (pow_pos ha _) (pow_pos hb _)
    have h₁ : 0 < (h.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi.le
    have h₂ : 0 < (h.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
    exact div_pos (div_pos (mul_pos (sqrt_pos.mpr (div_pos h₂ h₁)) hH)
      (pow_pos hr _)) (sqrt_pos.mpr hv)
  · refine (phase_entry_bound h j i hr ha hb hv).trans_eq ?_
    unfold A phaseAmplitude r
    ring

end QuantumCommon
