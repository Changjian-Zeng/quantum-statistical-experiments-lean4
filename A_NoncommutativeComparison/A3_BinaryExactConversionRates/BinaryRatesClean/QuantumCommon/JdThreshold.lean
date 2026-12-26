import QuantumCommon.JdDelivery
noncomputable section
namespace QuantumCommon
open Real
set_option maxHeartbeats 1600000

/-- A single large square suffices. We keep one extra read so that
the target has strictly fewer slots than the physical input. -/
theorem jdThreshold {a D E F r L : ℝ} {N q : ℕ}
    (ha : 0 < a) (hF : 0 ≤ F) (hl : 0 ≤ L) (hr : 0 ≤ r) (hq : 0 < q)
    (ht : r*(E+F+2*a) < (q:ℝ)*(a*N-r*(a*N+D)))
    (hL : log (1+L) ≤ (q:ℝ)^2*D + q*E + F) :
    let n := q^2*N
    let j := ⌈log (1+L)/a⌉₊ + 1
    r * (↑(n+j) : ℝ) < n := by
  intro n j
  have h := log_nonneg (show 1 ≤ 1+L by linarith)
  have hj : ((⌈log (1+L)/a⌉₊ : ℕ) : ℝ) < log (1+L)/a + 1 :=
    Nat.ceil_lt_add_one (div_nonneg h ha.le)
  have hj' := mul_lt_mul_of_pos_right hj ha
  rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul] at hj'
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hf := mul_le_mul_of_nonneg_right hq' (show 0 ≤ F+2*a by linarith)
  have hm : (j:ℝ)*a ≤ (q:ℝ)^2*D+q*(E+F+2*a) := by
    unfold j
    push_cast
    linarith only [hj',hL,hf]
  apply lt_of_mul_lt_mul_right _ ha.le
  unfold n
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hm hr,
    mul_lt_mul_of_pos_left ht (Nat.cast_pos.mpr hq : (0:ℝ) < q)]

theorem jdThreshold_large {a D E F r : ℝ} {N : ℕ}
    (h : r*(a*N+D) < a*N) (m : ℕ) :
    ∃ l : ℕ, m ≤ l ∧ r*(E+F+2*a) < (↑(2^l : ℕ):ℝ)*(a*N-r*(a*N+D)) := by
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt ((r*(E+F+2*a))/(a*N-r*(a*N+D)))
    (show (1:ℝ) < 2 by norm_num)
  refine ⟨max m l,le_max_left _ _,?_⟩
  push_cast
  exact (div_lt_iff₀ (sub_pos.mpr h)).mp (hl.trans_le
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_right _ _)))

theorem jdOverhead {L c K : ℝ} (q d : ℕ) (hl : 1 ≤ L) (hc : 1 ≤ c) (hk : 1 ≤ K) :
    log (1+L*c^(q^2)*K^(2*d*q)) ≤
      (q:ℝ)^2*log c + q*(2*d*log K) + log (2*L) := by
  have h : 1 ≤ L*c^(q^2)*K^(2*d*q) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ hc)) (one_le_pow₀ hk)
  have hl' : 0 < L := by linarith
  have hc' : 0 < c := by linarith
  have hk' : 0 < K := by linarith
  calc
    _ ≤ log (2*L*c^(q^2)*K^(2*d*q)) := log_le_log (by positivity) (by linarith only [h])
    _ = _ := by
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow]
      push_cast
      ring

end QuantumCommon
