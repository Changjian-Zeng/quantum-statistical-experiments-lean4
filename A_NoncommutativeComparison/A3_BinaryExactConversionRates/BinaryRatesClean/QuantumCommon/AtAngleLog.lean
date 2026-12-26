import QuantumCommon.AtAngleMass
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

open Real Filter

theorem atAngle_log_root {x : ℝ} (hx : 0 < x) : log x ≤ 2 * sqrt x := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  calc
    log x = log (sqrt x ^ 2) := congrArg log (Real.sq_sqrt hx.le).symm
    _ = 2 * log (sqrt x) := by rw [log_pow]; norm_num
    _ ≤ _ := by linarith

theorem atAngle_log_bound (a d m K : ℕ) (hm : 0 < m)
    (hk : 0 < K) (hu : K ≤ ((a*m+1)^(d^2))^3) :
    2 * log (K:ℝ) ≤ (12 * (d:ℝ)^2) * sqrt (((a:ℝ)+1) * m) := by
  have h : (K:ℝ) ≤ (((a:ℝ)*m+1)^(d^2))^3 := by exact_mod_cast hu
  have ht := log_le_log (show 0 < (K:ℝ) by exact_mod_cast hk) h
  rw [log_pow, log_pow, Nat.cast_pow, Nat.cast_ofNat] at ht
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have he := (atAngle_log_root (show 0 < (a:ℝ)*m+1 by positivity)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show (a:ℝ)*m+1 ≤ (a+1)*(m:ℝ) by linarith))
      (by norm_num : (0:ℝ) ≤ 2))
  linarith only [ht, mul_le_mul_of_nonneg_left he (sq_nonneg (d:ℝ))]

theorem atAngle_log_cutoff (a d m : ℕ) {ε : ℝ} (he : 0 < ε)
    (hm : 0 < m) (hn : (12 * (d:ℝ)^2)^2 * ((a:ℝ)+1) / ε^2 ≤ m) :
    ∀ K : ℕ, 0 < K → K ≤ ((a*m+1)^(d^2))^3 → 2 * log (K:ℝ) / (m:ℝ) ≤ ε := by
  intro K hk hu
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  apply (div_le_iff₀ hm').mpr
  apply (atAngle_log_bound a d m K hm hk hu).trans
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos he)).mp hn) hm'.le
  have hs : ((12 * (d:ℝ)^2) * sqrt (((a:ℝ)+1) * m))^2 ≤ (ε*m)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [h]
  nlinarith [mul_pos he hm']

theorem atAngle_log (a d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, 0 < K → K ≤ ((a*m+1)^(d^2))^3 →
      2 * log (K:ℝ) / (m:ℝ) ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((12 * (d:ℝ)^2)^2 * ((a:ℝ)+1) / ε^2)
  refine eventually_atTop.mpr ⟨N+1,fun m hm =>
    atAngle_log_cutoff a d m he (by omega) (hN.le.trans ?_)⟩
  exact_mod_cast (show N ≤ m by omega)

theorem atAngle_log_word (a d L : ℕ) (hL : 0 < L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ K : ℕ, 0 < K → K ≤ ((a*(p*L^2)+1)^(d^2))^3 →
      2 * log (K:ℝ) / ((p*L^2:ℕ):ℝ) ≤ ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (atAngle_log a d he)
  exact eventually_atTop.mpr ⟨N,fun p hp => hN _ (hp.trans (Nat.le_mul_of_pos_right p
    (pow_pos hL 2)))⟩

end QuantumCommon
