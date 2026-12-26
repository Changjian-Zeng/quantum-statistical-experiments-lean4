import QuantumCommon.PhaseRadius

noncomputable section
namespace QuantumCommon
open Real

def phaseDrift (c s r : ℝ) (h j : ℕ) : ℝ :=
  ((h-j:ℕ):ℝ) * (s*r/(c+s*r)) + j * (-(c*r)/(s-c*r))

variable {c s r : ℝ} {h j i : ℕ}

theorem phase_drift (hu : c^2+s^2=1) (hj : j ≤ h)
    (ha : 0 < c+s*r) (hb : 0 < s-c*r) :
    (phaseDrift c s r h j - i) * (c+s*r) * (s-c*r) =
      phaseAxis c s h j i * r - c*s*((h:ℝ)-i)*r^2 - c*s*i := by
  rw [phaseDrift, Nat.cast_sub hj, phaseAxis]
  rw [sub_mul, add_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ ha.ne', sub_mul, add_mul,
    mul_right_comm (_ * (_ / _)), mul_assoc _ (_ / _), div_mul_cancel₀ _ hb.ne']
  linear_combination -(j:ℝ) * r * hu

theorem phase_drift_curvature (hj : j ≤ h)
    (ha : 0 < c+s*r) (hb : 0 < s-c*r) :
    phaseCurvature c s r h j * (c+s*r) * (s-c*r) +
      r * (phaseDrift c s r h j - i) * (s*(s-c*r)-c*(c+s*r)) =
      r * (phaseAxis c s h j i - (j:ℝ)*(c^2+s^2-1) - 2*(c*s*((h:ℝ)-i))*r) := by
  rw [phaseCurvature, phaseDrift, Nat.cast_sub hj, phaseAxis]
  field_simp
  ring

theorem phase_stationary (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hj : j ≤ h) (h₀ : 0 < i) (hi : i < h)
    (hx : c*√i ≤ s*√((h:ℝ)-i)) (hg : 0 < phaseGap c s h j i) :
    let r := phaseRadius c s h j i
    0 < r ∧ 0 < c+s*r ∧ 0 < s-c*r ∧ phaseDrift c s r h j = i ∧
    phaseCurvature c s r h j = r * √(phaseDiscriminant c s h j i) / ((c+s*r)*(s-c*r)) ∧
    0 < phaseCurvature c s r h j := by
  intro r
  obtain ⟨hd,hr,hlt,hsq,he⟩ := phase_radius hc hs h₀ hi hg
  have ha : 0 < c+s*r := by unfold r; positivity
  have hv : 0 < (h:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
  have hb : 0 < s-c*r := by
    apply sub_pos.mpr
    apply (mul_lt_mul_iff_left₀ (Real.sqrt_pos.mpr hv)).mp
    rw [mul_assoc]
    exact (mul_lt_mul_of_pos_left hlt hc).trans_le hx
  have h₁ : phaseDrift c s r h j = i := by
    have h := phase_drift (i := i) hu hj ha hb
    rw [← he, add_sub_cancel_left, sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hb.ne')).resolve_right ha.ne')
  have h₂ : phaseCurvature c s r h j =
      r * √(phaseDiscriminant c s h j i) / ((c+s*r)*(s-c*r)) := by
    rw [eq_div_iff (mul_pos ha hb).ne', ← mul_assoc]
    have h := phase_drift_curvature (i := i) hj ha hb
    rw [h₁, sub_self, mul_zero, zero_mul, add_zero, hu, sub_self, mul_zero, sub_zero, hsq] at h
    exact h
  refine ⟨hr,ha,hb,h₁,h₂,?_⟩
  rw [h₂]
  exact div_pos (mul_pos hr (Real.sqrt_pos.mpr hd)) (mul_pos ha hb)

end QuantumCommon
