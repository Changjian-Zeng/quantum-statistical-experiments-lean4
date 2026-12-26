import QuantumCommon.EdgeRateScalar

/-! Scalar tests for an open rate. No positive lower bound on the target
probabilities is required. The two endpoints of [0,1] are included. -/
namespace QuantumCommon
open Real

theorem edge_strict_power {p q r : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hr : 0 < r) (h : p ≤ q ^ r)
    {n m : ℕ} (hn : 0 < n) (hm : (m:ℝ) < r*n) : p^n < q^m := by
  rcases hq.1.eq_or_lt with h₀ | h₀
  · rw [← h₀, zero_rpow hr.ne'] at h
    exact (hp.1.not_ge h).elim
  rcases hq.2.eq_or_lt with h₁ | h₁
  · rw [h₁,one_pow]
    exact pow_lt_one₀ hp.1.le hp.2 hn.ne'
  have e := log_le_log hp.1 h
  rw [log_rpow h₀] at e
  rw [← Real.log_lt_log_iff (pow_pos hp.1 n) (pow_pos h₀ m),log_pow,log_pow]
  calc
    _ ≤ (n:ℝ) * (r * log q) := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n)
    _ = r * n * log q := by ring
    _ < _ := mul_lt_mul_of_neg_right hm (log_neg h₀ h₁)

theorem edge_rate_obstruction {p q r : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (h : q ^ r < p) :
    ∃ b : ℝ, 0 ≤ b ∧ b < r ∧ ∀ n m : ℕ, p^n ≤ q^m → (m:ℝ) ≤ b*n := by
  have hr' : 0 < r := hr.lt_of_ne (by
    intro e
    rw [← e,Real.rpow_zero] at h
    exact hp.2.not_ge h.le)
  rcases hq.1.eq_or_lt with h₀ | h₀
  · refine ⟨0,le_rfl,hr',fun n m hm => ?_⟩
    by_cases e : m = 0
    · simp [e]
    rw [← h₀,zero_pow e] at hm
    exact ((pow_pos hp.1 n).not_ge hm).elim
  rcases hq.2.eq_or_lt with h₁ | h₁
  · rw [h₁,one_rpow] at h
    exact (hp.2.not_ge h.le).elim
  have hlog := Real.log_lt_log (rpow_pos_of_pos h₀ r) h
  rw [log_rpow h₀] at hlog
  exact ⟨log p / log q, (div_pos_of_neg_of_neg (log_neg hp.1 hp.2) (log_neg h₀ h₁)).le,
    (div_lt_iff_of_neg (log_neg h₀ h₁)).mpr hlog,fun n m => (edge_power_linear hp.1 h₀ h₁ n m).mp⟩

theorem edge_between {a r : ℝ} (ha : 0 ≤ a) (h : a < r) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ a*n < (m:ℝ) ∧ (m:ℝ) < r*n := by
  have hp := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(r-a))
  have hn' : 0 < n := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1/(r-a)) hn)
  refine ⟨n,⌊a*n⌋₊ + 1,hn',Nat.succ_pos _,?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (a*n)
  · rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg n)),(div_lt_iff₀ hp).mp hn]

end QuantumCommon
