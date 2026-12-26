import PeakShift

noncomputable section
namespace RayForms
open Real Filter Topology

set_option maxHeartbeats 500000

theorem peak_slope {N s : ℕ → ℝ} {ψ : ℕ → ℝ → ℝ} {b D η d : ℝ}
    (hb : 0 < b) (hd : 0 < D) (heta : 0 < η) (hn : Tendsto N atTop atTop)
    (hp : ∀ n, 0 < N n) (p : ∀ n, PeakAt (ψ n) (N n) b D (s n))
    (hs : ∀ n, s n < b / 4)
    (base : ∀ n, exp (η * N n) ≤ ψ n (exp (N n * (s n - b))))
    (h : ∀ᶠ n in atTop, exp 1 * ψ n (exp (N n * (s n - b))) - (exp 1 - 1) ≤
      ψ n (exp 1 * exp (N n * (s n - b))))
    (lim : Tendsto (fun n => 2 * D * s n) atTop (𝓝 d)) : 1 ≤ d := by
  let v := fun n => ψ n (exp (N n * (s n - b)))
  have tv : Tendsto v atTop atTop :=
    tendsto_atTop_mono base (tendsto_exp_atTop.comp (hn.const_mul_atTop heta))
  have te : Tendsto (fun n => (exp 1 - 1) / v n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tv
  have tl : Tendsto (fun n => exp 1 - (exp 1 - 1) / v n) atTop (𝓝 (exp 1)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := exp 1)).sub te
  have tc : Tendsto (fun n => D / N n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have tr : Tendsto (fun n => exp (2 * D * s n + D / N n)) atTop (𝓝 (exp d)) := by
    simpa only [add_zero] using (lim.add tc).rexp
  apply exp_le_exp.mp
  refine le_of_tendsto_of_tendsto tl tr ?_
  filter_upwards [h, tc.eventually (gt_mem_nhds (show 0 < D * (b / 4) by positivity))]
    with n low small
  have one : 1 ≤ v n := (one_le_exp ((mul_pos heta (hp n)).le : 0 ≤ η * N n)).trans (base n)
  have hx : 0 < v n := zero_lt_one.trans_le one
  have hy : 0 < ψ n (exp 1 * exp (N n * (s n - b))) := by
    apply lt_of_lt_of_le _ low
    have aux := mul_le_mul_of_nonneg_left one (exp_pos 1).le
    change 0 < exp 1 * v n - (exp 1 - 1)
    linarith only [aux]
  have lo : 0 ≤ s n + log (exp 1) / N n := by
    rw [log_exp]
    exact add_nonneg (p n).lo (div_nonneg zero_le_one (hp n).le)
  have hi : s n + log (exp 1) / N n ≤ b / 2 := by
    rw [log_exp]
    have a : 1 / N n < b / 4 := by
      apply lt_of_mul_lt_mul_left _ hd.le
      rw [← mul_div_assoc, mul_one]
      exact small
    linarith only [a, hs n]
  have upper := peak_shift (hp n) (p n) (exp_pos 1) hx hy lo hi
  rw [rpow_def_of_pos (exp_pos 1), log_exp, one_mul, one_pow, mul_one, ← exp_add (2 * D * s n)] at upper
  refine le_trans ?_ upper
  rw [le_div_iff₀ hx, sub_mul, div_mul_cancel₀ _ hx.ne']
  exact low

end RayForms

#print axioms RayForms.peak_slope
