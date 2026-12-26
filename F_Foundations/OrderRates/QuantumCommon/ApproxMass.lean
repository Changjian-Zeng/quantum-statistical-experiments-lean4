import Obstruction

/-! Keep the trace loss as one prefactor, independent of the output length. -/
namespace QuantumCommon
open QCert
open scoped ComplexOrder

/-- The truncation estimate applies at every prefix compatible with the error. -/
theorem approx_prefix_mass {n m k : ℕ} {δ : ℝ} (hk : k ≤ m)
    (hd : δ ≤ rare ^ k) (h : approxOK δ n m) :
    ((65025:ℝ)/65536)^n ≤ 2 * ((1:ℝ)/8)^k := by
  obtain ⟨T, ht, hs, hw, herr⟩ := h
  have ht' : (T (tpow leftR n)).trace = (tpow rightR m).trace := by
    rw [ht.2, tpow_trace, tpow_trace, leftR_valid.2, rightR_valid.2, one_pow, one_pow]
  obtain ⟨P, N, hp, hq, he, hh⟩ :=
    dist_split hw (tpow_pd rightR_valid.1 m).1 ht' herr
  have w := common_truncated ht he hs rightR_valid.1 rightC_psd rightC_mean
    sharedM_psd leftR_ge leftS_ge rightR_valid.2 rightS_valid.2 hp hq hh
    (by norm_num [rare,noise] : 0 ≤ rare) right_floor hk hd
  rw [sharedM_trace] at w
  exact w.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Complex.nonneg_iff.mp rightC_psd.trace_nonneg).1 rightC_trace k)
    (by norm_num))

theorem approx_mass {n m : ℕ} {δ : ℝ} (hn : 0 < n)
    (hd : δ ≤ rare ^ (min n m)) (h : approxOK δ n m) :
    ((65025:ℝ)/65536)^n ≤ 2 * ((1:ℝ)/8)^m := by
  have hm := approximate_finite hn hd h
  rw [min_eq_right (by omega : m ≤ n)] at hd
  exact approx_prefix_mass le_rfl hd h

theorem exp_mass {n m : ℕ} (hn : 0 < n) (h : expOK n m) :
    ((65025:ℝ)/65536)^n ≤ 2 * ((1:ℝ)/8)^m := by
  apply approx_mass hn _ h
  rw [exp_rate]
  exact pow_le_pow_of_le_one (by norm_num [rare,noise]) (by norm_num [rare,noise])
    (min_le_left n m)

end QuantumCommon
