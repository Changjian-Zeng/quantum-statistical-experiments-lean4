import QuantumCommon.WinLimitCore

/-! Polynomially growing environments satisfy the one-sided estimate.
The proof uses a tangent bound for the logarithm at a positive scale. -/

noncomputable section
namespace QuantumCommon
open Filter
set_option maxHeartbeats 1400000

theorem winLimit_log_linear {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    Real.log x ≤ δ*x - 1 - Real.log δ := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hδ hx)
  rwa [Real.log_mul hδ.ne' hx.ne',add_comm, ← le_sub_iff_add_le] at h

theorem winLimit_poly {e : ℕ → ℝ} {c : ℝ} {k : ℕ}
    (h : ∀ᶠ L : ℕ in atTop, 0 < e L ∧ e L ≤ c * ((L:ℝ)+1)^k) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, Real.log (e L) ≤ L*ε := by
  intro ε hε
  let δ := ε/2/((k:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have he : ((k:ℝ)+1) * δ = ε/2 := by unfold δ; field_simp
  let M := Real.log c + (k:ℝ) * (δ - 1 - Real.log δ)
  obtain ⟨N,hN⟩ := exists_nat_gt (M / (ε/2))
  filter_upwards [h,eventually_ge_atTop N] with L hl hn
  have hm := (div_lt_iff₀ (half_pos hε)).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hc : 0 < c := pos_of_mul_pos_left (hl.1.trans_le hl.2) (by positivity)
  have h₁ := Real.log_le_log hl.1 hl.2
  rw [Real.log_mul hc.ne' (by positivity),Real.log_pow] at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    (winLimit_log_linear hd (by positivity : 0 < (L:ℝ) + 1)) (Nat.cast_nonneg k)
  have h₃ := congrArg (fun x : ℝ => x * (L:ℝ)) he
  have h₄ := mul_nonneg hd.le (Nat.cast_nonneg L)
  unfold M at hm
  linarith only [h₁,h₂,h₃,h₄,hm]

end QuantumCommon
