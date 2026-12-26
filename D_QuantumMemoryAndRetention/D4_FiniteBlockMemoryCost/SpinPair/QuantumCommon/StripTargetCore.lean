import QuantumCommon.BandCenter
import QuantumCommon.PhaseComparisonUniform

noncomputable section
namespace QuantumCommon
open Real

variable {x y η : ℝ} {h i j : ℕ}

private theorem strip_index (hη : 0 < η) (hh : 0 < h)
    (hp : (i:ℝ)/h ∈ Set.Icc η (1-η)) :
    0 < i ∧ i < h ∧ spinLower 1 ≤ phaseMass h i ∧ phaseMass h i ≤ spinUpper η := by
  have ht : 0 < (h:ℝ) := by positivity
  have hi : 0 < i := by
    have hr := (lt_div_iff₀ ht).mp (hη.trans_le hp.1)
    rw [zero_mul] at hr
    exact_mod_cast hr
  have hi' : i < h := by
    have hr := (div_lt_one ht).mp (hp.2.trans_lt (by linarith : 1-η < 1))
    exact_mod_cast hr
  exact ⟨hi,hi',phase_mass_range hη hi hi' hp.1 hp.2⟩

theorem strip_target_estimate (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (hη : 0 < η) :
    ∃ U : ℝ, 0 < U ∧ ∀ h i j : ℕ, 0 < h →
    let a := (i:ℝ)/h
    let b := (j:ℝ)/h
    (a,b) ∈ phaseRegion x y η → 0 < phaseDeficit x y a b →
      targetEstimate x y h i j ≤ U * phaseScale x y h a b := by
  obtain ⟨l,u,hl,_,hb⟩ := phase_profile_uniform hx hy hη
  have hL := spin_lower_pos (by norm_num : (0:ℝ)<1)
  have hU := spin_upper_pos hη
  refine ⟨√(π/8)*(√(spinUpper η/spinLower 1)/√l),by positivity,?_⟩
  intro h i j hh a b hp hd
  obtain ⟨hi,hi',hmi,_⟩ := strip_index (i:=i) hη hh hp.1.1.1
  obtain ⟨hj,hj',hmj,hmj'⟩ := strip_index (i:=j) hη hh hp.1.1.2
  have hf := (hb a b hp).1
  have ha : (h:ℝ) * a = i := mul_div_cancel₀ _ (by positivity)
  have hb' : (h:ℝ) * b = j := mul_div_cancel₀ _ (by positivity)
  have hr := (phase_rescale (c:=x) (s:=y) hh hi' ha hb').2.2.2
  obtain ⟨hr',h₁,h₂,_,hv,_⟩ := phase_rescale_stationary hx hy hu hj'.le hi hi' ha hb' hp.1.2 hd
  have hs := phase_amplitude_scale hi hi' hj hj' hr' h₁ h₂ hv
  have hm : √(phaseMass h j / phaseMass h i) / √(phaseProfile x y a b) ≤
      √(spinUpper η/spinLower 1) / √l :=
    div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt (div_le_div₀ hU.le hmj' hL hmi))
      (sqrt_pos.mpr hl) (sqrt_le_sqrt hf)
  have hS : 0 ≤ phaseScale x y h a b := by unfold phaseScale; positivity
  rw [targetEstimate,ite_eq_right hi.ne',ite_eq_right hj.ne',hr,hs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hS) (sqrt_nonneg _)

end QuantumCommon

