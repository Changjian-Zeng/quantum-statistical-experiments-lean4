import QuantumCommon.RootPowers

/-! A positive factor shared by all repetitions leaves the limiting
root unchanged. A zero factor does not suffice. -/
namespace QuantumCommon
open Filter

theorem root_order_factor {a b : ℕ → ℝ} {r s : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (h : Tendsto (fun n : ℕ => (a n) ^ (1/(n:ℝ))) atTop (nhds r))
    (g : Tendsto (fun n : ℕ => (b n) ^ (1/(n:ℝ))) atTop (nhds s))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {c : ℝ} (hc : 0 < c)
    (hfg : ∀ k, a (n*k) * c ≤ b (m*k)) : r^n ≤ s^m := by
  have ht : Tendsto (fun k : ℕ => c ^ (1/(k:ℝ))) atTop (nhds (1:ℝ)) := by
    apply root_of_log_limit zero_lt_one (Eventually.of_forall fun _ => hc)
    rw [Real.log_one]
    have ht' : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := by
      apply tendsto_atTop.2
      intro y
      obtain ⟨N, hy⟩ := exists_nat_gt y
      filter_upwards [eventually_ge_atTop N] with k hk
      exact hy.le.trans (Nat.cast_le.mpr hk)
    exact tendsto_const_nhds.div_atTop ht'
  have hs := (root_mul_limit ha h hn).mul ht
  rw [mul_one] at hs
  apply le_of_tendsto_of_tendsto' hs (root_mul_limit hb g hm)
  intro k
  have hle := Real.rpow_le_rpow (mul_nonneg (ha _) hc.le) (hfg k)
    (by positivity : (0:ℝ) ≤ 1/(k:ℝ))
  rw [Real.mul_rpow (ha _) hc.le] at hle
  exact hle

theorem zero_factor_counterexample :
    ∃ a b : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ (∀ n, 0 ≤ b n) ∧
      Tendsto (fun n : ℕ => (a n) ^ (1/(n:ℝ))) atTop (nhds (1:ℝ)) ∧
      Tendsto (fun n : ℕ => (b n) ^ (1/(n:ℝ))) atTop (nhds (0:ℝ)) ∧
      (∀ k, a (1*k) * 0 ≤ b (1*k)) ∧ ¬ (1:ℝ)^(1:ℕ) ≤ (0:ℝ)^(1:ℕ) := by
  refine ⟨fun _ => 1, fun _ => 0, fun _ => zero_le_one, fun _ => le_rfl, ?_, ?_,
    fun _ => by simp, by norm_num⟩
  · simp only [Real.one_rpow]
    exact tendsto_const_nhds
  · apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact (Real.zero_rpow (by positivity : (1:ℝ)/(k:ℝ) ≠ 0)).symm

end QuantumCommon

