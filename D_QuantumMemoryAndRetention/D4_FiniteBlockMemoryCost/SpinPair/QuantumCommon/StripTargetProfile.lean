import QuantumCommon.StripTargetGate

noncomputable section
namespace QuantumCommon
open Real

theorem strip_target_profile {x y a b g : ℝ} {h i j : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1) (hi : 0 < i)
    (hg : g ≤ √(phaseDeficit x y a b)) (hg' : 0 < g)
    (hr : 0 < phaseRoot x y a b) (hs : 0 < y-x*phaseRoot x y a b)
    (hd : phaseDrift x y (phaseRoot x y a b) h j = i) :
    g^2 ≤ (h:ℝ) * √(phaseDeficit x y a b) * phaseProfile x y a b := by
  let r := phaseRoot x y a b
  have hl : 1 ≤ (h:ℝ) * (y*r/(x+y*r)) := by
    have h₀ : (1:ℝ) ≤ i := by exact_mod_cast hi
    refine h₀.trans (hd.symm.le.trans ?_)
    rw [phaseDrift]
    refine (add_le_of_nonpos_right ?_).trans ?_
    · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (div_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (mul_pos hx hr).le) hs.le)
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
        (div_nonneg (mul_pos hy hr).le (add_pos hx (mul_pos hy hr)).le)
  have ha : 0 < x+y*r := add_pos hx (mul_pos hy hr)
  have he : 1 ≤ (h:ℝ) * r / ((x+y*r)*(y-x*r)) := by
    rw [← mul_div_assoc, le_div_iff₀ ha, one_mul] at hl
    rw [le_div_iff₀ (mul_pos ha hs),one_mul]
    have h₁ : y*(y-x*r) ≤ 1 := by
      have h₀ : 0 ≤ y*x*r := mul_nonneg (mul_pos hy hx).le hr.le
      nlinarith only [hu,sq_nonneg x,h₀]
    exact (mul_le_mul_of_nonneg_right hl hs.le).trans
      (by convert mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg h) hr.le) h₁ using 1; ring)
  have hoff : g ≤ √(phaseOffset x y a b) := hg.trans (sqrt_le_sqrt
    (le_add_of_nonneg_right (by positivity)))
  refine le_trans (show g^2 ≤ √(phaseDeficit x y a b) * √(phaseOffset x y a b) from
    by rw [sq]; exact mul_le_mul hg hoff hg'.le (sqrt_nonneg _)) ?_
  refine (le_mul_of_one_le_right (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) he).trans_eq ?_
  unfold phaseProfile r
  ring

theorem strip_target_outer_constant :
    ∃ K : ℝ, 0 < K ∧ ∀ {h i j : ℕ} {x y g : ℝ},
    0 < x → 0 < y → x^2+y^2=1 → 0 < h → 0 < g →
    let a := (i:ℝ)/h
    let b := (j:ℝ)/h
    (a,b) ∈ phaseRegion x y (1/h) → g ≤ √(phaseDeficit x y a b) →
    targetEstimate x y h i j ≤ K * √h/g * exp (-((h:ℝ)*phaseRate x y a b)) := by
  have hL := spin_lower_pos (by norm_num : (0:ℝ)<1)
  have hU := spin_upper_pos (by norm_num : (0:ℝ)<1)
  refine ⟨√(π/8)*√(spinUpper 1/spinLower 1),by positivity,?_⟩
  intro h i j x y g hx hy hu hh hg a b hp hD
  have hd := (sqrt_pos.mp (hg.trans_le hD))
  have ht : 0 < (h:ℝ) := by positivity
  have hη : 0 < 1/(h:ℝ) := by positivity
  have hi : 0 < i := by
    have hh' := (lt_div_iff₀ ht).mp (hη.trans_le hp.1.1.1.1)
    simpa using hh'
  have hi' : i < h := by
    have hh' := (div_lt_one ht).mp (hp.1.1.1.2.trans_lt (by linarith : 1-1/(h:ℝ) < 1))
    exact_mod_cast hh'
  have hj : 0 < j := by
    have hh' := (lt_div_iff₀ ht).mp (hη.trans_le hp.1.1.2.1)
    simpa using hh'
  have hj' : j < h := by
    have hh' := (div_lt_one ht).mp (hp.1.1.2.2.trans_lt (by linarith : 1-1/(h:ℝ) < 1))
    exact_mod_cast hh'
  have hmi := (phase_mass_range hη hi hi' hp.1.1.1.1 hp.1.1.1.2).1
  have hmj := (phase_mass_range hη hj hj' hp.1.1.2.1 hp.1.1.2.2).2
  have ha : (h:ℝ) * a = i := mul_div_cancel₀ _ ht.ne'
  have hb : (h:ℝ) * b = j := mul_div_cancel₀ _ ht.ne'
  have hr := (phase_rescale (c:=x) (s:=y) hh hi' ha hb).2.2.2
  obtain ⟨hr',h₁,h₂,h₃,hv,_⟩ := phase_rescale_stationary hx hy hu hj'.le hi hi' ha hb hp.1.2 hd
  have hs := phase_amplitude_scale hi hi' hj hj' hr' h₁ h₂ hv
  have hd' := le_sqrt_of_sq_le (strip_target_profile hx hy hu hi hD hg hr' h₂ h₃)
  have hm : √(phaseMass h j / phaseMass h i) ≤ √(spinUpper 1/spinLower 1)*√h := by
    rw [← sqrt_mul (by positivity)]
    have he : spinUpper (1/(h:ℝ)) = spinUpper 1 * h := by
      unfold spinUpper
      field_simp
    rw [he] at hmj
    apply sqrt_le_sqrt
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hmj hL hmi
  rw [targetEstimate,ite_eq_right hi.ne',ite_eq_right hj.ne',hr,hs,phaseScale,neg_mul]
  have hg' := div_le_div₀ (by positivity) hm hg hd'
  rw [sqrt_mul (by positivity)] at hg'
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg'
      (sqrt_nonneg (π/8))) (exp_pos (-((h:ℝ)*phaseRate x y a b))).le) (le_of_eq ?_)) <;> ring

end QuantumCommon
