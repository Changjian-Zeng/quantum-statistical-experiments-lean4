import QuantumFlags.PairData
import Mathlib.Tactic.Linarith

/-! Trace bounds for an arbitrary nonzero qubit effect. Only the real part
of the off-diagonal entry is used in the two trace evaluations. -/
namespace QuantumFlags

private theorem positive_trace (a b t u v r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (det : 0 < a*b-t^2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : r^2 ≤ u*v) (ht : 0 < u+v) :
    0 < a*u + 2*t*r + b*v := by
  by_cases hz : r = 0
  · subst r
    rcases hu.eq_or_lt with h | h
    · subst u
      simpa using mul_pos hb (show 0 < v by linarith)
    · simpa using add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le hv)
  have hp := mul_pos det (sq_pos_of_ne_zero hz)
  have hm := mul_nonneg (mul_pos ha hb).le (sub_nonneg.mpr hr)
  have hs : 0 < a*u * (a*u + 2*t*r + b*v) := by
    nlinarith only [hp, hm, sq_nonneg (a*u + t*r)]
  exact pos_of_mul_pos_right hs (mul_nonneg ha.le hu)

theorem effect_scalars (u v r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : r^2 ≤ u*v)
    (ht : 0 < u+v) :
    (0 < (2/3)*u + 2*w*r + (1/3)*v) ∧
    ((u+v)/40 ≤ (1/3)*u + 2*c*r + (2/3)*v) ∧
    (|2*r| ≤ u+v) ∧
    (∀ x y : ℝ, 0 ≤ ((2/3)*u)*x^2 + 2*(w*r)*x*y + ((1/3)*v)*y^2) := by
  refine ⟨positive_trace _ _ _ _ _ _ rho_minors.1 (by norm_num) rho_minors.2 hu hv hr ht,
    ?_, ?_, ?_⟩
  · have h := positive_trace _ _ _ u v r sigma_shift_minors.1
      (by norm_num : (0:ℝ) < 2/3 - 1/40) sigma_shift_minors.2 hu hv hr ht
    linarith only [h]
  · apply (sq_le_sq₀ (abs_nonneg _) ht.le).mp
    rw [sq_abs]
    nlinarith only [hr, sq_nonneg (u-v)]
  · intro x y
    have hx := mul_nonneg hu (sq_nonneg x)
    have hy := mul_nonneg hv (sq_nonneg y)
    have hs : (r*x*y)^2 ≤ u*x^2 * (v*y^2) := by
      nlinarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg (x*y))]
    rcases (add_nonneg hx hy).eq_or_lt with h | h
    · have hzero : u*x^2 = 0 := by linarith
      rw [hzero, zero_mul] at hs
      have hz : r*x*y = 0 := by nlinarith only [hs]
      nlinarith only [h, congrArg (fun z : ℝ => w*z) hz, hzero]
    · have hp := positive_trace _ _ _ _ _ _ rho_minors.1
        (by norm_num : (0:ℝ) < 1/3) rho_minors.2 hx hy hs h
      linarith only [hp]

end QuantumFlags
