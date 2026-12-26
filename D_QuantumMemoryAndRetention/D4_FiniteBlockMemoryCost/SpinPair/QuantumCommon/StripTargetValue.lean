import QuantumCommon.StripTargetFloor

noncomputable section
namespace QuantumCommon
open Real

theorem strip_target_normalize {m h : ℕ} {x y u v η d w : ℝ}
    (hm : 0 < m) (hη : 0 < η) (hd : 0 < d) (hw : 0 < w)
    (hh : η*m ≤ h) (hg : d/w ≤ √(phaseDeficit x y u v)) :
    w * phaseScale x y h u v ≤
      (√(η*d))⁻¹ * (√((m:ℝ)/w^3))⁻¹ * exp (-((h:ℝ)*phaseRate x y u v)) := by
  have hn : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) hh
  have hD := (div_pos hd hw).trans_le hg
  have he : √(η*d) * √((m:ℝ)/w^3) * w ≤ √((h:ℝ) * √(phaseDeficit x y u v)) := by
    rw [le_sqrt (by positivity) (by positivity),mul_pow,mul_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul hh hg (by positivity) hn.le)
    field_simp
  rw [phaseScale,neg_mul,mul_div_assoc',div_le_iff₀ (by positivity)]
  have hf := mul_le_mul_of_nonneg_right he
    (show 0 ≤ (√(η*d))⁻¹ * (√((m:ℝ)/w^3))⁻¹ * exp (-((h:ℝ)*phaseRate x y u v)) by positivity)
  rw [mul_comm (_ * _ * exp _)]
  refine le_trans (le_of_eq ?_) hf
  field_simp

theorem strip_target_value {x y η a b ℓ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1) (hη : 0 < η)
    (ha : 0 < a) (hb : 0 < b) (hℓ : 0 < ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {p q t v w : ℝ}, 0 < m → 1 ≤ w →
    bandMargin m p q x y t v (bandWidth a b ℓ w) →
    ∀ j, stripTargetInner m p q t v η j →
    bandTipValue m p q x y t v (bandWidth a b ℓ w) j ≤
      C * (√((m:ℝ)/w^3))⁻¹ * exp (-stripTargetCost m p q x y t v j) := by
  obtain ⟨U,hU,hbound⟩ := strip_target_estimate hx hy hu hη
  let d := √((a+b)/(4*max ℓ 1))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨(1+1/(2*d))*U*(√(η*d))⁻¹,by positivity,?_⟩
  intro m p q t v w hm hw hM j hI
  have hw' := zero_lt_one.trans_le hw
  dsimp only [bandTipValue]
  split
  · next h =>
    obtain ⟨hm',hi,hk⟩ := hI h.1 h.2
    have hh : 0 < m-2*j.val := by
      exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<η*m) hm')
    have hg := (band_width ha hb hℓ hw).1
    obtain ⟨hr,hg',hD⟩ := strip_target_floor hx hy hη hh h.1 h.2 hg
      (hM j h.1 h.2).2.2.1 hi hk
    have ht := hbound _ _ _ hh hr hD
    have hs := strip_target_normalize hm hη hd hw' hm' hg'
    have hc : 1+1/(2*bandWidth a b ℓ w) ≤ (1+1/(2*d))*w := by
      change 1+1/(2*(d/w)) ≤ _
      rw [add_mul,one_mul]
      exact add_le_add hw (le_of_eq (by field_simp))
    refine le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
    refine le_trans (mul_le_mul_of_nonneg_right hc (by unfold phaseScale; positivity)) ?_
    have hf := mul_le_mul_of_nonneg_left hs (show 0 ≤ (1+1/(2*d))*U by positivity)
    unfold stripTargetCost
    dsimp only
    convert hf using 1 <;> ring
  · positivity

end QuantumCommon
