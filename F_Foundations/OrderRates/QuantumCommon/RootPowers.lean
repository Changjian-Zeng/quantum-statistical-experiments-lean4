import QuantumCommon.RootLimit

/-! Fixed positive block lengths may be repeated before taking asymptotic
roots. The sequence itself may vanish, so logarithms are not used. -/
namespace QuantumCommon
open Filter

theorem root_mul_limit {a : ℕ → ℝ} {r : ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun n : ℕ => (a n) ^ (1/(n:ℝ))) atTop (nhds r))
    {m : ℕ} (hm : 0 < m) :
    Tendsto (fun k : ℕ => (a (m*k)) ^ (1/(k:ℝ))) atTop (nhds (r^m)) := by
  have ht : Tendsto (fun k : ℕ => m*k) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    exact hk.trans (Nat.le_mul_of_pos_left k hm)
  apply ((h.comp ht).pow m).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  change (a (m*k) ^ (1/((m*k:ℕ):ℝ)))^m = _
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [← Real.rpow_mul_natCast (ha _), Nat.cast_mul,
    show 1/((m:ℝ)*k)*m = 1/(k:ℝ) by field_simp]

theorem root_order {a b : ℕ → ℝ} {r s : ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (h : Tendsto (fun n : ℕ => (a n) ^ (1/(n:ℝ))) atTop (nhds r))
    (g : Tendsto (fun n : ℕ => (b n) ^ (1/(n:ℝ))) atTop (nhds s))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hfg : ∀ k, a (n*k) ≤ b (m*k)) :
    r^n ≤ s^m := by
  apply le_of_tendsto_of_tendsto' (root_mul_limit ha h hn) (root_mul_limit hb g hm)
  intro k
  exact Real.rpow_le_rpow (ha _) (hfg k) (by positivity)

end QuantumCommon

