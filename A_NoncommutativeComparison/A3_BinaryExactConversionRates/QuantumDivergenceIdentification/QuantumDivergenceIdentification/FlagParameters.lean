import QuantumDivergenceIdentification.Passage

/-! Binary laws for logarithmic values and the lower endpoint. -/
noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter

theorem logarithm_mix_ne {x y z a b c u p : ℝ}
    (hc : c ≠ 0) (hu : 0 < u) (ha : 0 < a) (hb : 0 < b)
    (hm : p * a + (1 - p) * b ≠ 0)
    (ex : x = c * Real.log a) (ey : y = c * Real.log b)
    (ez : z = c * Real.log (p * a + (1 - p) * b)) :
    z / u = y / u + H ((u / c : ℝ) : EReal) p (x / u - y / u) := by
  have hs : u / c ≠ 0 := div_ne_zero hu.ne' hc
  have e : u / c * (x / u - y / u) = Real.log a - Real.log b := by
    rw [ex, ey]
    field_simp
  have q : 1 - p + p * (a / b) = (p * a + (1 - p) * b) / b := by
    field_simp
    ring
  simp only [H, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_eq_zero, hs, ite_false,
    EReal.toReal_coe]
  rw [e, Real.exp_sub, Real.exp_log ha, Real.exp_log hb, q, Real.log_div hm hb.ne', ez, ey]
  field_simp
  ring

theorem logarithm_mix {x y z a b c u p : ℝ}
    (hc : c ≠ 0) (hu : 0 < u) (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (ex : x = c * Real.log a) (ey : y = c * Real.log b)
    (ez : z = c * Real.log (p * a + (1 - p) * b)) :
    z / u = y / u + H ((u / c : ℝ) : EReal) p (x / u - y / u) := by
  have l : 0 < p := by linarith [hp.1]
  have r : 0 < 1 - p := by linarith [hp.2]
  exact logarithm_mix_ne hc hu ha hb (add_pos (mul_pos l ha) (mul_pos r hb)).ne' ex ey ez

theorem minimum_mix (x y p : ℝ) {u : ℝ} (hu : 0 < u) :
    min x y / u = y / u + H ⊥ p (x / u - y / u) := by
  simp only [H, bot_ne_top, ite_false, ite_true]
  rcases le_total x y with le | le
  · rw [min_eq_left le, min_eq_right (sub_nonpos.mpr (div_le_div_of_nonneg_right le hu.le))]
    ring
  · rw [min_eq_right le, min_eq_left (sub_nonneg.mpr (div_le_div_of_nonneg_right le hu.le)),
      add_zero]

end QuantumDivergenceIdentification
