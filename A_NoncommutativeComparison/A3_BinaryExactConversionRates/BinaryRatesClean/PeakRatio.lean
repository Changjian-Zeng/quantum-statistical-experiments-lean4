import PeakSlope
import RayPeakSelection

noncomputable section
namespace RayForms
open Real Filter Topology

set_option maxHeartbeats 600000

theorem peak_ratio {ψ : ℕ → ℝ → ℝ} {N s : ℕ → ℝ} {b D η C d : ℝ}
    (p : ∀ n, PeakData (ψ n) (N n) b D η C) (hn : Tendsto N atTop atTop)
    (pk : ∀ n, PeakAt (ψ n) (N n) b D (s n)) (hs : ∀ n, s n < b / 4)
    (lim : Tendsto (fun n => 2 * D * s n) atTop (𝓝 d)) (hd : 1 ≤ d)
    {u ε : ℝ} (hu : 0 < u) (he : 0 < ε) :
    ∀ᶠ n in atTop, exp (N n * (s n - b)) / u < 1 ∧
      ψ n (exp (N n * (s n - b)) / u) ≤
        (u ^ (-d) + ε) * ψ n (exp (N n * (s n - b))) := by
  have hb := (p 0).hb
  have hD := (p 0).hd
  have t : Tendsto (fun n => log u⁻¹ / N n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have tl : Tendsto (fun n => 2 * D * (s n + log u⁻¹ / N n)) atTop (𝓝 d) := by
    simpa only [mul_add, mul_zero, add_zero] using lim.add (t.const_mul (2 * D))
  have tc : Tendsto (fun n => D * (log u⁻¹) ^ 2 / N n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have tr : Tendsto (fun n => (u⁻¹) ^ (2 * D * s n) * exp (D * (log u⁻¹) ^ 2 / N n))
      atTop (𝓝 (u ^ (-d))) := by
    simp only [rpow_def_of_pos (inv_pos.mpr hu), rpow_def_of_pos hu,
      log_inv, neg_mul, mul_neg]
    simpa only [log_inv, neg_mul, exp_zero, mul_one] using
      ((lim.const_mul (log u⁻¹)).rexp.mul tc.rexp)
  filter_upwards [tl.eventually (lt_mem_nhds (zero_lt_one.trans_le hd)),
    t.eventually (gt_mem_nhds (show 0 < b / 4 by positivity)),
    tr.eventually (gt_mem_nhds (lt_add_of_pos_right (u ^ (-d)) he))]
    with n low high upper
  have lo : 0 ≤ s n + log u⁻¹ / N n := by
    exact (pos_of_mul_pos_right low (by positivity : 0 ≤ 2 * D)).le
  have hi : s n + log u⁻¹ / N n ≤ b / 2 := by linarith only [hs n, high]
  have hn' := (p n).hn
  have mem (z : ℝ) (hz : z ≤ b / 2) : exp (N n * (z - b)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨exp_pos _, exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hn' (by linarith only [hz, hb]))⟩
  have aux := mem _ hi
  have e : N n * ((s n + log u⁻¹ / N n) - b) = log u⁻¹ + N n * (s n - b) := by
    field_simp
    ring
  rw [e, exp_add, exp_log (inv_pos.mpr hu)] at aux
  rw [div_eq_inv_mul]
  have hx := (p n).pos _ (mem _ (pk n).hi)
  exact ⟨aux.2, (div_le_iff₀ hx).mp
    ((peak_shift hn' (pk n) (inv_pos.mpr hu) hx ((p n).pos _ aux) lo hi).trans upper.le)⟩

end RayForms

#print axioms RayForms.peak_ratio
