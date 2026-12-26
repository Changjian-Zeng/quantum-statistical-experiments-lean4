import QuantumSpectral.MeetRates
import QuantumSpectral.MeetCap

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open scoped Matrix.Norms.Frobenius
variable {t r a : ℝ}

theorem short_strict_mean (ha : 0 < h) (hb : h < 1) (ht : 0 < t)
    (H : Real.exp ((1/(1-h)) * -(h*r)) *
      ((t*shortU h)^(1/(1-h):ℝ) + (t*shortV h)^(1/(1-h):ℝ)) ≤ 1) :
    t < shortCap r h := by
  unfold shortCap
  rw [mul_comm,← div_lt_iff₀ (Real.exp_pos _)]
  apply shortX_lt ha hb (by positivity)
  have u := shortU_pos h
  have v := shortV_pos h
  rw [div_mul_eq_mul_div t _ (shortU h), div_mul_eq_mul_div t _ (shortV h),Real.div_rpow (by positivity) (by positivity),
    Real.div_rpow (by positivity) (by positivity),← add_div,Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp,← mul_div_assoc,mul_comm _ (_ + _),mul_div_assoc,← Real.exp_sub,
    show 1/(1-h) * -(h*shortR) - h*(r-shortR)*(1/(1-h)) =
      1/(1-h) * -(h*r) by ring,mul_comm]
  exact H

def shortBeaten (r t : ℝ) : Prop :=
  t ≤ max (shortCap r 0) (shortCap r 1) ∨ ∃ z ∈ Ioo (0:ℝ) 1, t < shortCap r z

theorem short_single_bound {P : Space 4} (hp : P.PosSemidef) (ap : shortA * P = shortCommon)
    (e : ∀ u : ℝ, (matPosRpow (tilt (Real.exp r • P) (shortDiag t t) u) (1/(1-u))).trace.re =
      Real.exp ((1/(1-u)) * -(u*r)) *
      ((t*shortU u)^(1/(1-u):ℝ) + (t*shortV u)^(1/(1-u):ℝ)))
    (ht : 0 < t) (dom : shortDiag t t ∈ bareRegion (augmentedTests {P} r)) :
    shortBeaten r t := by
  rw [augmentedTests,image_singleton] at dom
  rcases (single_dom_iff (hp.smul (Real.exp_pos _).le)
    (shortDiag_psd ht.le ht.le)).mp dom with ell|b|⟨u,hu,_,f⟩
  · rw [shortDiag_trace] at ell
    left
    apply le_max_of_le_left
    rw [short_cap_zero]
    linarith
  · left
    apply le_max_of_le_right
    have l := short_cap_order hp ap ht.le ht.le b
    nlinarith [short_cap_pos r 1]
  · rw [e] at f
    exact Or.inr ⟨u,hu,short_strict_mean hu.1 hu.2 ht f⟩

theorem short_states : StateFamily {shortP,shortQ} := by
  refine ⟨⟨shortP,by simp⟩,?_⟩
  simp only [mem_insert_iff,mem_singleton_iff]
  rintro _ (rfl|rfl)
  · exact shortP_flat
  · exact shortQ_flat

theorem short_source : StateFamily {shortRho} :=
  ⟨singleton_nonempty _,by rintro _ rfl; exact shortRho_flat⟩

def shortOld (r : ℝ) := sSup (familyValues openValues {shortRho} {shortP,shortQ} r)
def shortNew (r : ℝ) := sInf (strictCosts {shortRho} {shortP,shortQ} r)

theorem short_old (r : ℝ) : shortOld r =
    max (strongRate {shortRho} {shortP} r) (strongRate {shortRho} {shortQ} r) :=
  pair_supremum short_source isCompact_singleton short_states
    (fun G hg => ((short_bare G).mp hg).2) r

theorem short_new (r : ℝ) : shortNew r = strongRate {shortRho} {shortP,shortQ} r :=
  (strict_infimum short_source short_states r).2.2.1

theorem short_beaten (r : ℝ) : shortBeaten r (Real.exp (shortOld r)/2) := by
  have ht : 0 < Real.exp (shortOld r)/2 := by positivity
  have v : shortOld r ≤ max (strongRate {shortRho} {shortP} r) (strongRate {shortRho} {shortQ} r) :=
    (short_old r).le
  rcases le_max_iff.mp v with u|u
  · apply short_single_bound shortP_flat.1 shortA_P
      (fun z => meet_scaled_left ht ht r z _) ht
    rw [← shortRho_scale]
    exact ⟨shortRho_flat.1.smul (Real.exp_pos _).le,
      ((Positive.strong_power shortRho_flat (T := {shortP})
        ⟨by simpa using shortP_flat.1,isCompact_singleton⟩ r _).1.mp u)⟩
  · apply short_single_bound shortQ_flat.1 shortA_Q
      (fun z => meet_scaled_right ht ht r z _) ht
    rw [← shortRho_scale]
    exact ⟨shortRho_flat.1.smul (Real.exp_pos _).le,
      ((Positive.strong_power shortRho_flat (T := {shortQ})
        ⟨by simpa using shortQ_flat.1,isCompact_singleton⟩ r _).1.mp u)⟩

end QuantumSpectral
