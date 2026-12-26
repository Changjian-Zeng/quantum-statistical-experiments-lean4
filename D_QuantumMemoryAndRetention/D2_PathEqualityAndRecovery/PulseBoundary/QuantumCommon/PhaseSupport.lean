import QuantumCommon.PhaseSupportSlope

noncomputable section
namespace QuantumCommon
open Real

variable {c s η x y a b e t : ℝ}

private theorem radial_mvt {l u : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hl : 0 < l) (hu : 0 < s-c*u) (hlt : l < u) (x y : ℝ) :
    ∃ z ∈ Set.Ioo l u, phaseRadialSlope c s x y z =
      (phaseRadial c s x y u - phaseRadial c s x y l)/(u-l) := by
  have hh (z : ℝ) (hz : z ∈ Set.Icc l u) :
      HasDerivAt (phaseRadial c s x y) (phaseRadialSlope c s x y z) z := by
    have hz' := hl.trans_le hz.1
    exact phase_radial_slope hz' (by positivity)
      (hu.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hz.2 hc.le) s))
  exact exists_hasDerivAt_eq_slope _ _ hlt
    (fun z hz => (hh z hz).continuousAt.continuousWithinAt)
    (fun z hz => hh z ⟨hz.1.le,hz.2.le⟩)

theorem phase_radial_max (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hη : 0 < η) (hp : (x,y) ∈ phaseRegion c s η)
    (ht : 0 < t) (h₂ : 0 < s-c*t) (ht' : t ≤ √(x/(1-x))) :
    phaseRadial c s x y t ≤ phaseRate c s x y := by
  let r := phaseRoot c s x y
  obtain ⟨hx,hx',_,_⟩ := phase_region_interior hη hp
  obtain ⟨_,_,hr,_,hr'⟩ := phase_region_root hc hs hη hp
  have he := (phase_root_equations hc hs hη hp).2
  have hn : 0 ≤ c*s*(x-r^2*(1-x)) := by unfold r; rw [he]; positivity
  have hr₀ : r ≤ √(x/(1-x)) := le_sqrt_of_sq_le ((le_div_iff₀ hx').mpr
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (mul_pos hc hs))))
  change phaseRadial c s x y t ≤ phaseRadial c s x y r
  rcases lt_trichotomy t r with h|h|h
  · obtain ⟨z,hz,hz'⟩ := radial_mvt hc hs ht hr' h x y
    have hsz : 0 < s-c*z :=
      hr'.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hz.2.le hc.le) s)
    have h₀ := (phase_radial_sign hc hs hu hη hp (ht.trans hz.1) hsz (hz.2.le.trans hr₀)).1 hz.2.le
    rw [hz',le_div_iff₀ (sub_pos.mpr h),zero_mul] at h₀
    exact sub_nonneg.mp h₀
  · rw [h]
  · obtain ⟨z,hz,hz'⟩ := radial_mvt hc hs hr h₂ h x y
    have hsz : 0 < s-c*z :=
      h₂.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hz.2.le hc.le) s)
    have h₀ := (phase_radial_sign hc hs hu hη hp (hr.trans hz.1) hsz (hz.2.le.trans ht')).2 hz.1.le
    rw [hz',div_le_iff₀ (sub_pos.mpr h),zero_mul] at h₀
    exact sub_nonpos.mp h₀

theorem phase_support (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hη : 0 < η) (hp : (x,y) ∈ phaseRegion c s η) (ha : 0 ≤ a)
    (h : ∀ r : ℝ, 0 ≤ r → (c+s*r)^2 + exp (-2*b)*(s-c*r)^2 ≤
      exp (-2*e)*(1+exp (2*a)*r^2)) :
    e-a*x-b*y ≤ phaseRate c s x y := by
  obtain ⟨hx,hx',hy,hy'⟩ := phase_region_interior hη hp
  have hxy : c*√x < s*√(1-x) := by
    have hd : 0 ≤ phaseDeficit c s x y := hp.2
    refine lt_of_le_of_ne hp.1.2 (fun he => ?_)
    rw [phaseDeficit,he,sub_self,zero_pow (by decide : 2 ≠ 0)] at hd
    linarith
  have ht : 0 < phaseTrial a x := by unfold phaseTrial; positivity
  have ht' : phaseTrial a x ≤ √(x/(1-x)) :=
    mul_le_of_le_one_left (sqrt_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  have h₂ : 0 < s-c*phaseTrial a x := by
    apply sub_pos.mpr
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht' hc.le) ?_
    rw [Real.sqrt_div hx.le, ← mul_div_assoc, div_lt_iff₀ (sqrt_pos.mpr hx')]
    exact hxy
  exact (phase_trial_radial hx hx' hy hy' (by positivity) h₂ (h _ ht.le)).trans
    (phase_radial_max hc hs hu hη hp ht h₂ ht')

end QuantumCommon
