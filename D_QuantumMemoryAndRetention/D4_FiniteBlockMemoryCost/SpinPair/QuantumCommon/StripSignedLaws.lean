import QuantumCommon.StripSigned

noncomputable section
namespace QuantumCommon
open Real

variable {c s x y η : ℝ}

theorem strip_signed_laws (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (hη : 0 < η)
    (hp : (x,y) ∈ phaseRegion c s η) :
    let A := stripSignedA c s x y
    let B := stripSignedB c s x y
    let C := stripSignedC c s x y
    let D := stripSignedD c s x
    let t := stripSignedT c s x y
    0 < D ∧ 0 ≤ t ∧ t < A ∧ s*t < B ∧ c*t < C ∧
    x = (A^2-t^2)/(2*c*s*D) ∧ 1-y = (B^2-(s*t)^2)/(2*c*s*D) ∧
    y = (C^2-(c*t)^2)/(2*c*s*D) ∧ -A+s*B-c*C=0 := by
  intro A B C D t
  obtain ⟨hx,hx',hy,hy'⟩ := phase_region_interior hη hp
  have hd : 0 ≤ phaseDeficit c s x y := hp.2
  have hD : 0 < D := by unfold D stripSignedD; positivity
  have ht : 0 ≤ t := sqrt_nonneg _
  have hA : 0 < A := by
    unfold A
    rw [strip_signed_axis hx hx']
    positivity
  have hB : 0 < B := add_pos (mul_pos hc hD) (mul_pos hs hA)
  have hC : 0 < C := by
    have hf := pow_le_pow_left₀ (by positivity : 0 ≤ c*√x)
      (show c*√x ≤ s*√(1-x) from hp.1.2) 2
    rw [mul_pow,mul_pow,sq_sqrt hx.le,sq_sqrt hx'.le] at hf
    have hz : 0 < s^2*(1-x)-c^2*x+y := by linarith only [hf,hy]
    unfold C stripSignedC stripSignedD stripSignedA
    convert mul_pos hc hz using 1
    ring
  have hW : 0 < 2*c*s*D := by positivity
  have h₁ : A^2-t^2 = x*(2*c*s*D) := strip_signed_discriminant hc hs hη hp
  have h₂ : B^2-(s*t)^2 = (1-y)*(2*c*s*D) := by
    change (c*D+s*A)^2-(s*t)^2 = _
    unfold D stripSignedD A stripSignedA at h₁ ⊢
    linear_combination s^2*h₁+2*c*s*(2*c*s*(1-x))*hu
  have h₃ : C^2-(c*t)^2 = y*(2*c*s*D) := by
    change (s*D-c*A)^2-(c*t)^2 = _
    unfold D stripSignedD A stripSignedA at h₁ ⊢
    linear_combination c^2*h₁
  refine ⟨hD,ht,?_,?_,?_,(eq_div_iff hW.ne').mpr h₁.symm,
    (eq_div_iff hW.ne').mpr h₂.symm,(eq_div_iff hW.ne').mpr h₃.symm,?_⟩
  · nlinarith only [hA,ht,h₁,mul_pos hx hW]
  · nlinarith only [hB,mul_nonneg hs.le ht,h₂,mul_pos hy' hW]
  · nlinarith only [hC,mul_nonneg hc.le ht,h₃,mul_pos hy hW]
  · change -A+s*(c*D+s*A)-c*(s*D-c*A)=0
    linear_combination A*hu

end QuantumCommon
