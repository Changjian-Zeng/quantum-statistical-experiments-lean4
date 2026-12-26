import QuantumSpectral.StrongClosure
import QuantumSpectral.StrongRate

namespace QuantumSpectral
open Set Filter Topology

variable {m : ℕ} {S T : Set (Space m)}

theorem rate_closure (hs : StateFamily S) (ht : StateFamily T) (r : ℝ) :
    strongRate (closure S) (closure T) r = strongRate S T r := by
  simp only [strongRate, best_closure hs ht]

theorem rate_closure_inter (hs : StateFamily S) (ht : StateFamily T)
    (hi : (closure S ∩ closure T).Nonempty) (r : ℝ) : strongRate S T r = max 0 r := by
  rcases le_total r 0 with hr | hr
  · rw [rate_zero hs ht hr, max_eq_left hr]
  rw [max_eq_right hr]
  apply tendsto_nhds_unique (rate_tendsto hs ht r)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hx : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [best_closure_inter hs ht hi, min_eq_right (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) hr)), Real.log_exp]
  rw [eq_div_iff hx.ne']
  ring

theorem rate_of_uniform (hs : StateFamily S) (ht : StateFamily T)
    {r δ : ℝ} (hd : 0 < δ) (hu : ∀ n, δ ≤ bestSuccess S T n r) : strongRate S T r = 0 := by
  refine le_antisymm ?_ (rate_nonneg hs ht r)
  have h : Tendsto (fun n : ℕ => -Real.log δ / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto' (rate_tendsto hs ht r) h
  exact fun n => div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hd (hu n)))
    (Nat.cast_nonneg n)

end QuantumSpectral
