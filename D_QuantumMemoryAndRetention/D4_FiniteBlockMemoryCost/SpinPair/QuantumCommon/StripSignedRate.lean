import QuantumCommon.StripSignedLaws

noncomputable section
namespace QuantumCommon
open Real

private theorem signed_pair {A t D k z f : ℝ} (ht : 0 ≤ t) (hA : t < A)
    (hD : 0 < D) (hk : 0 < k) (hf : 0 < f) (hz : 0 < z)
    (hd : D = f*k) (h : z=(A^2-t^2)/(f*D)) :
    log ((A-t)/D) = (log z-log k)/2-stripSignedLog (t/A) ∧
    log ((A+t)/D) = (log z-log k)/2+stripSignedLog (t/A) := by
  have hm := sub_pos.mpr hA
  have hp := ht.trans_lt hA
  have hn : 0 < A+t := by positivity
  have he : z/k = (A-t)/D * ((A+t)/D) := by
    rw [h,hd]
    field_simp
    ring
  have hl := congrArg log he
  rw [log_div hz.ne' hk.ne',log_mul (by positivity) (by positivity),
    log_div hm.ne' hD.ne', log_div hn.ne' hD.ne'] at hl
  have hl' : stripSignedLog (t/A) = (log (A+t)-log (A-t))/2 := by
    rw [stripSignedLog, show 1+t/A = (A+t)/A by field_simp,
      show 1-t/A = (A-t)/A by field_simp,log_div hn.ne' hp.ne',log_div hm.ne' hp.ne']
    ring
  rw [hl',log_div hm.ne' hD.ne', log_div hn.ne' hD.ne']
  constructor <;> linarith only [hl]

variable {c s x y η : ℝ}

theorem strip_signed_root (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (hη : 0 < η)
    (hp : (x,y) ∈ phaseRegion c s η) :
    phaseRoot c s x y = (stripSignedA c s x y-stripSignedT c s x y)/stripSignedD c s x := by
  obtain ⟨hD,ht,hA,_⟩ := strip_signed_laws hc hs hu hη hp
  obtain ⟨hx,hx',_⟩ := phase_region_interior hη hp
  have h₁ := strip_signed_discriminant hc hs hη hp
  have h₂ := strip_signed_axis hx hx' c s y
  have ha := ht.trans_lt hA
  change 2*(c*s*x)/(phaseDeficit c s x y+2*c*s*√x*√(1-x)+stripSignedT c s x y) = _
  rw [← h₂,div_eq_div_iff (by positivity) hD.ne']
  linear_combination -h₁

theorem strip_signed_rate (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (hη : 0 < η)
    (hp : (x,y) ∈ phaseRegion c s η) :
    let A := stripSignedA c s x y
    let B := stripSignedB c s x y
    let C := stripSignedC c s x y
    let t := stripSignedT c s x y
    phaseRate c s x y = -x*stripSignedLog (t/A)+(1-y)*stripSignedLog (s*t/B)-
      y*stripSignedLog (c*t/C) := by
  intro A B C t
  let D := stripSignedD c s x
  obtain ⟨hx,hx',hy,hy'⟩ := phase_region_interior hη hp
  obtain ⟨hD,ht,hA,hB,hC,h₁,h₂,h₃,_⟩ := strip_signed_laws hc hs hu hη hp
  have hf : 0 < 2*c*s := by positivity
  have ha := (signed_pair ht hA hD hx' hf hx rfl h₁).1
  have hb := (signed_pair (mul_nonneg hs.le ht) hB hD hx' hf hy' rfl h₂).1
  have hd := (signed_pair (mul_nonneg hc.le ht) hC hD hx' hf hy rfl h₃).2
  have h₄ : c+s*phaseRoot c s x y = (B-s*t)/D := by
    rw [strip_signed_root hc hs hu hη hp]
    change c+s*((A-t)/D) = (c*D+s*A-s*t)/D
    have hD' : 0 < D := hD
    field_simp
    ring
  have h₅ : s-c*phaseRoot c s x y = (C+c*t)/D := by
    rw [strip_signed_root hc hs hu hη hp]
    change s-c*((A-t)/D) = (s*D-c*A+c*t)/D
    have hD' : 0 < D := hD
    field_simp
    ring
  dsimp only [phaseRate,phaseEntropy]
  rw [h₄,h₅,strip_signed_root hc hs hu hη hp,ha,hb,hd]
  unfold A B C t
  ring

end QuantumCommon

