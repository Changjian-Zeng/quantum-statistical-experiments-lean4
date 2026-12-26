import QuantumCommon.JdPositive
noncomputable section
namespace QuantumCommon
open Real

theorem jdPeak_growth {b : ℝ}  (l : ℕ) :
    1+4^l*(b-1) ≤ jdPeak b l := by
  induction l with
  | zero => simp [jdPeak]
  | succ l ih =>
    rw [jdPeak,pow_succ]
    nlinarith only [ih,sq_nonneg (jdPeak b l - 1)]

theorem jdPeak_two {k l : ℕ} (hk : 0 < k) (hl : k ≤ 4^l) :
    2 ≤ jdPeak (1+(k:ℝ)⁻¹) l := by
  refine le_trans ?_ (jdPeak_growth _)
  have ht := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 4^l by exact_mod_cast hl)
    (show 0 ≤ (k:ℝ)⁻¹ by positivity)
  rw [mul_inv_cancel₀ (by positivity)] at ht
  linarith

theorem jdPeak_depth (k : ℕ) (hk : 0 < k) :
    ∃ l : ℕ, k ≤ 4^l ∧ (2^l)^2 ≤ 4*k := by
  have he : ∃ l : ℕ, k ≤ 4^l := ⟨k,(Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left (show 2 ≤ 4 by decide) k)⟩
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  have hu : (2^(Nat.find he))^2 = 4^(Nat.find he) := by
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  rw [hu]
  cases h : Nat.find he with
  | zero => simp; omega
  | succ n =>
    have he' := Nat.find_min he (show n < Nat.find he by omega)
    rw [pow_succ']
    omega
end QuantumCommon
