import QuantumCommon.ArcEntropy
import QuantumCommon.ArcSpectrum

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

def arcDen (p q c s u : ℝ) : ℝ :=
  spinSlope p * u * √(1-u^2) + spinSlope q * arcOpp c s u * arcAlong c s u

def arcRate (p q c s u : ℝ) : ℝ :=
  spinSlope p * spinSlope q * s*c / arcDen p q c s u

def arcSite (p q c s u : ℝ) : ℝ := 1 / (1 + exp (arcRate p q c s u))

variable {p q c s u : ℝ}

theorem arc_den (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (h : c^2+s^2=1) (hu : 0 ≤ u) (hu' : u ≤ s) :
    0 < arcDen p q c s u := by
  obtain ⟨hv,hw,ht,hi⟩ := arc_range hc hs h hu hu'
  have h₁ := spin_slope_pos hp hp'
  have h₂ := spin_slope_pos hq hq'
  unfold arcDen
  rcases hu.eq_or_lt with rfl|hpos
  · have h₃ := hi hs
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (mul_pos h₂ h₃) ht)
  · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos h₁ hpos) hv) (by positivity)

theorem arc_site (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (h : c^2+s^2=1) (hu : 0 ≤ u) (hu' : u ≤ s) :
    0 < arcSite p q c s u ∧ arcSite p q c s u < 1/2 ∧
    spinSlope (arcSite p q c s u) = arcRate p q c s u := by
  have h₁ := spin_slope_pos hp hp'
  have h₂ := spin_slope_pos hq hq'
  have hd := arc_den hp hp' hq hq' hc hs h hu hu'
  have hr : 0 < arcRate p q c s u := by unfold arcRate; positivity
  have ht := Real.one_lt_exp_iff.mpr hr
  unfold arcSite spinSlope
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  have he : ∀ x : ℝ, 0 < x → (1-1/(1+x))/(1/(1+x))=x := by
    intro x hx
    field_simp
    ring
  rw [he _ (exp_pos _), log_exp]

theorem arc_zero (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) :
    arcSite p q c s 0=p := by
  have h₂ := spin_slope_pos hq hq'
  have he : arcRate p q c s 0=spinSlope p := by
    simp only [arcRate,arcDen,arcOpp,arcAlong,mul_zero,zero_pow (by decide : 2 ≠ 0),
      sub_zero, sqrt_one, mul_one,add_zero,zero_add]
    field_simp
  rw [arcSite,he,spinSlope,exp_log (div_pos (by linarith) hp)]
  field_simp
  ring

theorem arc_end (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (h : c^2+s^2=1) :
    arcSite p q c s s=q ∧ arcOpp c s s=0 := by
  have h₁ := spin_slope_pos hp hp'
  have hv : √(1-s^2)=c := by rw [show 1-s^2=c^2 by linarith,sqrt_sq hc.le]
  have hw : arcOpp c s s=0 := by rw [arcOpp,hv]; ring
  have he : arcRate p q c s s=spinSlope q := by
    rw [arcRate,arcDen,hw,hv]
    simp only [mul_zero,zero_mul,add_zero]
    field_simp
  refine ⟨?_,hw⟩
  rw [arcSite,he,spinSlope,exp_log (div_pos (by linarith) hq)]
  field_simp
  ring

end QuantumCommon
