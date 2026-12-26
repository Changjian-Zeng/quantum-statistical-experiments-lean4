import VectorConclusion

noncomputable section
namespace TargetForms
open Real

set_option maxHeartbeats 500000

variable {I : Type} [Fintype I]

theorem weight_log (w t x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) {a : ℝ} (ha : 0 < a)
    (b : a ≤ 4 * ∑ i, w i * (exp (t i) * x i)) :
    ∃ i, -log 4 ≤ log (x i) - log a + t i := by
  obtain ⟨j,hj,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, w i ≠ 0 by rw [hs]; exact one_ne_zero)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => exp (t i) * x i) ⟨j,hj⟩
  have cmp : (∑ k, w k * (exp (t k) * x k)) ≤ exp (t i) * x i := by
    calc
      _ ≤ ∑ k, w k * (exp (t i) * x i) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hi k hk) (hw k)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  have h := log_le_log ha (b.trans (mul_le_mul_of_nonneg_left cmp (by norm_num)))
  rw [log_mul (by norm_num : (4 : ℝ) ≠ 0) (mul_pos (exp_pos _) (hx i)).ne',
    log_mul (exp_pos _).ne' (hx i).ne', log_exp] at h
  exact ⟨i, by linarith only [h]⟩

theorem weight_exp (w x : I → ℝ) (hs : ∑ i, w i = 1)
    (hx : ∀ i, 0 < x i) {a : ℝ} (ha : 0 < a)
    (b : 0 ≤ ∑ i, w i * (log (x i) - log a)) :
    a ≤ ∏ i, x i ^ w i := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul] at b
  calc
    a = exp (log a) := (exp_log ha).symm
    _ ≤ exp (∑ i, w i * log (x i)) := exp_le_exp.mpr (sub_nonneg.mp b)
    _ = _ := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_comm, Real.rpow_def_of_pos (hx i)]

end TargetForms

#print axioms TargetForms.weight_log
#print axioms TargetForms.weight_exp
