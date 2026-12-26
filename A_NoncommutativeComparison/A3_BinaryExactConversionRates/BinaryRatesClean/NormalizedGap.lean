import SignedWeights

noncomputable section
namespace RayForms
open Real

set_option maxHeartbeats 450000

theorem normalized_gap {a b q θ C N A : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : q ≤ b) (ht : 0 < θ)
    (hlo : exp (-C * N) * b ≤ a) (gap : b ^ (1 - θ) * a ^ θ < A ^ θ * q)
    (hA : 0 < A) :
    a / b < A ∧ (exp (-C * N) / A) ^ θ < q / b := by
  have core : ((a / b) / A) ^ θ < q / b := by
    rw [div_rpow (div_pos ha hb).le hA.le, div_rpow ha.le hb.le,
      div_lt_iff₀ (rpow_pos_of_pos hA _), ← mul_lt_mul_iff_left₀ hb]
    calc
      _ = b ^ (1 - θ) * a ^ θ := by rw [rpow_sub hb, rpow_one]; ring
      _ < A ^ θ * q := gap
      _ = _ := by field_simp
  constructor
  · by_contra! h
    have one : 1 ≤ (a / b) / A := (one_le_div hA).mpr h
    exact (not_le.mpr core) (((div_le_one hb).mpr hq).trans (one_le_rpow one ht.le))
  · exact lt_of_le_of_lt (rpow_le_rpow (div_pos (exp_pos _) hA).le
      (div_le_div_of_nonneg_right ((le_div_iff₀ hb).mpr hlo) hA.le) ht.le) core

theorem normalized_exp {a b q θ C N L K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : q ≤ b) (ht : 0 < θ)
    (hlo : exp (-C * N) * b ≤ a) (gap : b ^ (1 - θ) * a ^ θ < exp (N * L) ^ θ * q)
    (hk : C + L ≤ K) (hn : 0 ≤ N) :
    a / b < exp (N * L) ∧ exp (-K * θ * N) < q / b := by
  obtain ⟨low, high⟩ := normalized_gap ha hb hq ht hlo gap (exp_pos _)
  refine ⟨low, lt_of_le_of_lt ?_ high⟩
  rw [← exp_sub, rpow_def_of_pos (exp_pos _), log_exp, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg ht.le hn)]

end RayForms

#print axioms RayForms.normalized_gap
#print axioms RayForms.normalized_exp
