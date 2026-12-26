import QuantumCommon.AtAngleLog

noncomputable section
namespace QuantumCommon
open Real Filter
set_option maxHeartbeats 1600000

/-- The auxiliary length may depend arbitrarily on the requested ratio.
    All logarithmic estimates are made at the full length k*m. -/
theorem atReturn_limit (a b d e : ℕ) (X Y C : ℝ)
    (h : ∀ N : ℕ, ∃ k m K B : ℕ, N ≤ k ∧ 0 < k ∧ 0 < m ∧ 0 < K ∧ 0 < B ∧
      K ≤ ((k*m*a+1)^(d^2))^3 ∧ B ≤ ((k*m*b+1)^(e^2))^3 ∧
      ((k*m:ℕ):ℝ)*Y ≤ ((k*m:ℕ):ℝ)*X + m*C + 2*log K + 2*log B) : Y ≤ X := by
  by_contra! hx
  let ε := (Y-X)/4
  have he : 0 < ε := div_pos (sub_pos.mpr hx) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((atAngle_log a d he).and (atAngle_log b e he))
  obtain ⟨L,hL⟩ := exists_nat_gt (C/ε)
  obtain ⟨k,m,K,B,hk,hk',hm,hK,hB,h₁,h₂,h₃⟩ := h (max N L)
  have hn : N ≤ k*m := ((le_max_left N L).trans hk).trans (Nat.le_mul_of_pos_right k hm)
  have hl : C/ε < k := hL.trans_le (Nat.cast_le.mpr ((le_max_right N L).trans hk))
  have hp : 0 < ((k*m:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk' hm)
  rw [Nat.mul_comm (k*m) a] at h₁
  rw [Nat.mul_comm (k*m) b] at h₂
  have ha := (div_le_iff₀ hp).mp ((hN _ hn).1 K hK h₁)
  have hb := (div_le_iff₀ hp).mp ((hN _ hn).2 B hB h₂)
  have hc : m*C ≤ ε*((k*m:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left ((div_lt_iff₀ he).mp hl).le
      (Nat.cast_nonneg m)).trans_eq (by ring)
  have hd := mul_pos (sub_pos.mpr hx) hp
  unfold ε at ha hb hc
  linarith only [hd,ha,hb,hc,h₃]

end QuantumCommon
