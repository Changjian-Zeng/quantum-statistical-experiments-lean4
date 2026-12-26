import QuantumSpectral.StrongRate
import QuantumSpectral.AbsorbPowers

/-! A sequence of finite approximations may change with block length. -/
namespace QuantumSpectral
open Filter Topology

variable {m : ℕ} {S T : Set (Space m)}

theorem moving_error (hs : StateFamily S) (ht : StateFamily T) {F : ℕ → Set (Space m)}
    (hf : ∀ n, StateFamily (F n)) (hsub : ∀ n, F n ⊆ T)
    (h : ∀ (n : ℕ) (r : ℝ), bestSuccess S (F n) n r ≤
      (((n+1)^(m^2) : ℕ):ℝ) * bestSuccess S T n r) (n : ℕ) (r : ℝ) :
    0 ≤ -Real.log (bestSuccess S T n r) / n - (-Real.log (bestSuccess S (F n) n r) / n) ∧
    -Real.log (bestSuccess S T n r) / n - (-Real.log (bestSuccess S (F n) n r) / n) ≤
      Real.log (((n+1)^(m^2) : ℕ):ℝ) / n := by
  have bt := (best_bounds hs ht n r).1
  have bf := (best_bounds hs (hf n) n r).1
  have small := Real.log_le_log bt (best_restrict hs ht hs (Set.Subset.refl S) (hsub n) n
    (le_refl r))
  have large := Real.log_le_log bf (h n r)
  rw [Real.log_mul (by positivity) bt.ne'] at large
  rw [← sub_div]
  exact ⟨div_nonneg (by linarith) (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

theorem polynomial_log_limit (d : ℕ) :
    Tendsto (fun n : ℕ => Real.log (((n+1)^d : ℕ):ℝ) / n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    refine Eventually.of_forall fun n => ha.trans_le (div_nonneg (Real.log_nonneg ?_) (by positivity))
    exact_mod_cast (show (1 : ℕ) ≤ (n+1)^d from Nat.one_le_iff_ne_zero.mpr (by positivity))
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      eventual_power_le zero_lt_one (Real.one_lt_exp_iff.mpr hb) d 1] with n hn he
    have hpow : (((n+1)^d : ℕ):ℝ) ≤ Real.exp ((n:ℝ)*b) := by
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, one_pow, one_mul, mul_one,
        Real.exp_nat_mul] using he
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_exp, mul_comm] at hlog
    exact lt_of_le_of_lt ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr hlog) hba

theorem moving_rate (hs : StateFamily S) (ht : StateFamily T) {F : ℕ → Set (Space m)}
    (hf : ∀ n, StateFamily (F n)) (hsub : ∀ n, F n ⊆ T)
    (h : ∀ (n : ℕ) (r : ℝ), bestSuccess S (F n) n r ≤
      (((n+1)^(m^2) : ℕ):ℝ) * bestSuccess S T n r) (r : ℝ) :
    Tendsto (fun n : ℕ => -Real.log (bestSuccess S (F n) n r) / n) atTop
      (𝓝 (strongRate S T r)) := by
  have full := rate_tendsto hs ht r
  have low := full.sub (polynomial_log_limit (m^2))
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low full (fun n => ?_) (fun n => ?_)
  · exact sub_le_comm.mp (moving_error hs ht hf hsub h n r).2
  · exact sub_nonneg.mp (moving_error hs ht hf hsub h n r).1

end QuantumSpectral
