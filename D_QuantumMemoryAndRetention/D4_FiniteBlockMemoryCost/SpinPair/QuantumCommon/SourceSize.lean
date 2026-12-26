import QuantumCommon.SourceThreshold

/-! Polynomial prefactors on a cubic window. -/
namespace QuantumCommon
open Real

variable {n m : ℕ} {w M S C J : ℝ}

theorem source_window_size (hw : 1 ≤ w) (hM : 16384 ≤ M) (hn : M*w^3 ≤ n) :
    0 < n ∧ M ≤ (n:ℝ)/w^2 ∧ (n:ℝ) ≤ ((n:ℝ)/w^2)^3 := by
  have hw' := zero_lt_one.trans_le hw
  have hM' : 1 ≤ M := by linarith
  have hz : w^3 ≤ n := (le_mul_of_one_le_left (by positivity) hM').trans hn
  have hn' := (pow_pos hw' 3).trans_le hz
  refine ⟨by exact_mod_cast hn', (le_div_iff₀ (by positivity)).mpr ?_, ?_⟩
  · refine le_trans ?_ hn
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by decide : 2 ≤ 3))
      (zero_le_one.trans hM')
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc
    _ = (n:ℝ) * (w^3)^2 := by ring
    _ ≤ (n:ℝ) * (n:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz 2) hn'.le
    _ = _ := by ring

theorem source_window_log (hn : 0 < n) (hS : 16384 ≤ S) (hs : (n:ℝ) ≤ S^3) :
    log n ≤ S/16 := by
  have hp : 0 < S := by linarith
  have hr : 128 ≤ √S := by
    rw [Real.le_sqrt (by norm_num) hp.le]
    norm_num
    exact hS
  have ht := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at ht
  have hm := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg S)
  rw [← sq, Real.sq_sqrt hp.le] at hm
  have hx := Real.log_le_log (by positivity) hs
  rw [Real.log_pow] at hx
  norm_num at hx
  linarith only [hm,ht,hx,hS]

theorem source_window_error (hn : 0 < n) (hS : 0 ≤ S) (hs : log n ≤ S/16) :
    √n * exp (-S/2) ≤ 1 := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_sqrt (Nat.cast_nonneg _), Real.log_one]
  linarith only [hS,hs]

theorem source_rate_log (hn : 0 < n) (hw : 1 ≤ w) (hc : 32*C ≤ w)
    (hj : J ≤ C/w^3) (hs : log n ≤ ((n:ℝ)/w^2)/16) :
    -log ((√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*J)) ≤ ((n:ℝ)/w^2)/16 := by
  have hw' := zero_lt_one.trans_le hw
  have hx : (n:ℝ)/w^3 ≤ n :=
    div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hw)
  have hl := Real.log_le_log (by positivity) hx
  have hh : J ≤ 1/w^2/32 := by
    refine hj.trans ?_
    field_simp
    linarith only [hc]
  have hv := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_sqrt
    (by positivity), Real.log_exp]
  rw [← mul_div_assoc, ← mul_div_assoc, mul_one] at hv
  linarith only [hl,hs,hv]

end QuantumCommon
