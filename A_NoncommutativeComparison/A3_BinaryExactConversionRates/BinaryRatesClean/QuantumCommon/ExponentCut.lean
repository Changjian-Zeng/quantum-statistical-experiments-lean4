import QuantumCommon.FiniteGap

/-! Integer truncation with a fixed additive loss. The strict threshold is
necessary as well as sufficient for this particular truncation test. -/
namespace QuantumCommon
open Filter QCert

theorem prefix_exp_iff {lam : ℝ} {n k : ℕ} :
    Real.exp (-lam * (n:ℝ)) ≤ rare ^ k ↔ (k:ℝ) * decay ≤ lam * n := by
  rw [← exp_rate, Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff, mul_comm decay]

theorem eventual_exp_prefix_iff {s c lam : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    (∀ᶠ n : ℕ in atTop, ∃ k : ℕ, s * (n:ℝ) + c < (k:ℝ) ∧
      Real.exp (-lam * (n:ℝ)) ≤ rare ^ k) ↔ s * decay < lam := by
  constructor
  · intro h
    obtain ⟨n, ⟨k, h₁, h₂⟩, hn⟩ := (h.and (eventually_gt_atTop 0)).exists
    have hk : s * (n:ℝ) < k := (le_add_of_nonneg_right hc).trans_lt h₁
    have hl := (mul_lt_mul_of_pos_right hk decay_pos).trans_le (prefix_exp_iff.mp h₂)
    exact lt_of_mul_lt_mul_right (by rwa [mul_right_comm s] at hl : s * decay * n < lam * n)
      (Nat.cast_nonneg n)
  · intro hl
    have hd : 0 < lam - s * decay := sub_pos.mpr hl
    obtain ⟨N, hN⟩ := exists_nat_gt ((c+1)*decay / (lam - s*decay))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hgap : (c+1)*decay < (n:ℝ) * (lam - s*decay) :=
      (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
    refine ⟨⌊s * n + c⌋₊ + 1, ?_, prefix_exp_iff.mpr ?_⟩
    · rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    · rw [Nat.cast_add, Nat.cast_one]
      have hf : (⌊s * n + c⌋₊ : ℝ) ≤ s * n + c := Nat.floor_le (by positivity)
      apply (mul_le_mul_of_nonneg_right (add_le_add hf (le_refl (1:ℝ))) decay_pos.le).trans
      linarith only [hgap]

theorem exp_prefix {lam : ℝ} (hl : massSlope * QCert.decay < lam) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ k : ℕ, massSlope * (n:ℝ) + 1 / 3 < (k:ℝ) ∧
      Real.exp (-lam * (n:ℝ)) ≤ QCert.rare ^ k :=
  (eventual_exp_prefix_iff massSlope_pos.le (by norm_num)).mpr hl

end QuantumCommon
