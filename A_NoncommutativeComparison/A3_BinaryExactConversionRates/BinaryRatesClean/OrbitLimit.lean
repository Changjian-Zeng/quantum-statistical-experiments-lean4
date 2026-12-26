import CompleteStep

noncomputable section
namespace JointLift
open Real Filter Topology

theorem sublinear_power {s C K : ℝ} {a b : ℕ → ℝ}
    (hs : 0 < s) (hu : s < 1) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hab : ∀ n, a n ≤ C * (b n) ^ (1-s)) (h0 : b 0 = 0)
    (hstep : ∀ n, b (n+1) ≤ K + b n) :
    Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 0) := by
  have bound (n : ℕ) : b n ≤ K * (n : ℝ) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_comm _ K]
      exact (hstep n).trans (add_le_add_right ih K)
  have lim : Tendsto (fun n : ℕ => C * K ^ (1-s) * (n : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop).const_mul (C * K ^ (1-s))
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (ha n) (Nat.cast_nonneg _)) ?_ lim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := (hab n).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hb n) (bound n) (sub_nonneg.mpr hu.le)) hc)
  apply (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)).trans_eq
  rw [Real.mul_rpow hk (Nat.cast_nonneg n), ← mul_assoc, mul_div_assoc,
    ← Real.rpow_sub_one (by positivity : (n : ℝ) ≠ 0), show 1-s-1 = -s by ring]

end JointLift
#print axioms JointLift.sublinear_power
