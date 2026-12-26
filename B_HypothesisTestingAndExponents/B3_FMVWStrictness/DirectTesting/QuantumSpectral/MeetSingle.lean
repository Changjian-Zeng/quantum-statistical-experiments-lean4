import QuantumSpectral.MeetActual

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


variable {t h r : ℝ}

def shortSingle (r h : ℝ) :=
  if h=1 then Real.exp r * (8/33)
  else Real.exp (h*r) * (shortU h ^ (1/(1-h):ℝ) + shortV h ^ (1/(1-h):ℝ)) ^ (-(1-h))

theorem short_single_pos (r h : ℝ) : 0 < shortSingle r h := by
  have u := shortU_pos h
  have v := shortV_pos h
  unfold shortSingle
  split <;> positivity

theorem short_single_zero (r : ℝ) : shortSingle r 0 = shortCap r 0 := by
  rw [short_cap_zero]
  norm_num [shortSingle,shortU,shortV,Real.rpow_neg]

theorem short_single_one (r : ℝ) : shortSingle r 1 = shortCap r 1 := by
  rw [short_cap_one,shortSingle,ite_eq_left rfl]

theorem short_single_iff (ht : 0 < t) (r : ℝ) (hh : h < 1) :
    Real.exp (1/(1-h) * -(h*r)) *
        ((t*shortU h)^(1/(1-h):ℝ) + (t*shortV h)^(1/(1-h):ℝ)) ≤ 1 ↔
      t ≤ shortSingle r h := by
  have u := shortU_pos h
  have v := shortV_pos h
  let p := 1/(1-h)
  have pp : 0 < p := one_div_pos.mpr (sub_pos.mpr hh)
  let S := (shortU h)^p + (shortV h)^p
  have sp : 0 < S := by unfold S; positivity
  rw [Real.mul_rpow ht.le u.le,Real.mul_rpow ht.le v.le,← mul_add]
  change Real.exp (p * -(h*r)) * (t^p*S) ≤ 1 ↔ _
  rw [← Real.log_nonpos_iff (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_mul (by positivity) sp.ne',Real.log_rpow ht,
    ← Real.log_le_log_iff ht (short_single_pos r h),shortSingle,ite_eq_right hh.ne,
    Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
  change _ ↔ Real.log t ≤ h*r + Real.log (S ^ (-(1-h)))
  rw [Real.log_rpow sp]
  have e : p * (1-h) = 1 := one_div_mul_cancel (sub_pos.mpr hh).ne'
  conv_rhs => rw [← mul_le_mul_iff_right₀ pp]
  constructor <;> intro l
  · linear_combination l + Real.log S * e
  · linear_combination l - Real.log S * e


theorem short_single_below (r : ℝ) (hh : h ∈ Icc (0:ℝ) 1) :
    shortSingle r h ≤ Real.exp (shortOld r) / 2 := by
  rcases hh.1.eq_or_lt with z|a
  · rw [← z,short_single_zero]
    exact (le_max_left _ _).trans (short_floor r)
  rcases hh.2.eq_or_lt with z|b
  · rw [z,short_single_one]
    exact (le_max_right _ _).trans (short_floor r)
  have ht : Positive.PositiveFamily {shortP} := ⟨by simpa using shortP_flat.1,isCompact_singleton⟩
  have p := short_single_pos r h
  rw [short_old]
  apply le_trans _ (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (le_max_left _ _))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [← short_rate_radial ht p r,shortJ_diag,shortDiag_smul,mul_one,
    augmentedTests,image_singleton,single_dom_iff (shortP_flat.1.smul (Real.exp_pos _).le)
    (shortDiag_psd p.le p.le)]
  refine Or.inr (Or.inr ⟨h,⟨a,b⟩,meet_support_left _ _ _,?_⟩)
  rw [meet_scaled_left p p,short_single_iff p r b]

theorem short_single_above {P : Space 4} (hp : P.PosSemidef)
    (ap : shortA * P = shortCommon)
    (e : ∀ u : ℝ, (matPosRpow (tilt (Real.exp r • P) (shortDiag t t) u) (1/(1-u))).trace.re =
      Real.exp ((1/(1-u)) * -(u*r)) *
      ((t*shortU u)^(1/(1-u):ℝ) + (t*shortV u)^(1/(1-u):ℝ)))
    (ht : 0 < t) (dom : shortDiag t t ∈ bareRegion (augmentedTests {P} r)) :
    ∃ h ∈ Icc (0:ℝ) 1, t ≤ shortSingle r h := by
  rw [augmentedTests,image_singleton] at dom
  rcases (single_dom_iff (hp.smul (Real.exp_pos _).le)
    (shortDiag_psd ht.le ht.le)).mp dom with ell|b|⟨u,hu,_,f⟩
  · rw [shortDiag_trace] at ell
    refine ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩
    rw [short_single_zero,short_cap_zero]
    linarith
  · refine ⟨1,right_mem_Icc.mpr zero_le_one,?_⟩
    rw [short_single_one]
    have l := short_cap_order hp ap ht.le ht.le b
    nlinarith [short_cap_pos r 1]
  · rw [e,short_single_iff ht r hu.2] at f
    exact ⟨u,⟨hu.1.le,hu.2.le⟩,f⟩

theorem short_single_attain (r : ℝ) :
    ∃ h ∈ Icc (0:ℝ) 1, Real.exp (shortOld r)/2 ≤ shortSingle r h := by
  have ht : 0 < Real.exp (shortOld r)/2 := by positivity
  have v : shortOld r ≤ max (strongRate {shortRho} {shortP} r) (strongRate {shortRho} {shortQ} r) :=
    (short_old r).le
  rcases le_max_iff.mp v with u|u
  · apply short_single_above shortP_flat.1 shortA_P
      (fun z => meet_scaled_left ht ht r z _) ht
    rw [← shortRho_scale]
    exact ⟨shortRho_flat.1.smul (Real.exp_pos _).le,
      ((Positive.strong_power shortRho_flat (T := {shortP})
        ⟨by simpa using shortP_flat.1,isCompact_singleton⟩ r _).1.mp u)⟩
  · apply short_single_above shortQ_flat.1 shortA_Q
      (fun z => meet_scaled_right ht ht r z _) ht
    rw [← shortRho_scale]
    exact ⟨shortRho_flat.1.smul (Real.exp_pos _).le,
      ((Positive.strong_power shortRho_flat (T := {shortQ})
        ⟨by simpa using shortQ_flat.1,isCompact_singleton⟩ r _).1.mp u)⟩

theorem short_single_exact (r : ℝ) :
    IsGreatest (shortSingle r '' Icc (0:ℝ) 1) (Real.exp (shortOld r)/2) := by
  obtain ⟨h,hi,le⟩ := short_single_attain r
  refine ⟨⟨h,hi,le_antisymm (short_single_below r hi) le⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact short_single_below r hz

end QuantumSpectral

#print axioms QuantumSpectral.shortSingle
#print axioms QuantumSpectral.short_single_pos
#print axioms QuantumSpectral.short_single_zero
#print axioms QuantumSpectral.short_single_one
#print axioms QuantumSpectral.short_single_iff
#print axioms QuantumSpectral.short_single_below
#print axioms QuantumSpectral.short_single_above
#print axioms QuantumSpectral.short_single_attain
#print axioms QuantumSpectral.short_single_exact
