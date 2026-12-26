import QuantumCommon.WinBase

/-! The strict margin absorbs one ceiling and the constant factor in the
scale. Only a one-sided subexponential bound on the environment is used. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert Filter
set_option maxHeartbeats 1000000

variable {q r c : ℝ} {a b L : ℕ} {C e : ℕ → ℝ}

theorem winLimit_round (hq : 0 < q) (hu : q < 1) (hc : 1 ≤ c) :
    (binFlagCount c q : ℝ) * (-Real.log q) < Real.log c + (-Real.log q) := by
  have hq' : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hu)
  by_cases h : c = 1
  · simpa [binFlagCount,h] using hq'
  rw [binFlagCount,ite_eq_right h,ite_eq_right hq.ne']
  have hm := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hc) hq'.le)
  have he := mul_lt_mul_of_pos_right hm hq'
  rwa [add_mul,div_mul_cancel₀ _ hq'.ne',one_mul] at he

theorem winLimit_finite (hq : 0 < q) (hu : q < 1) (ha : 0 < a) (hr : 0 < r)
    (hl : 0 < L) (hc : 1 ≤ c)
    (hm : Real.log c + (-Real.log q) ≤ L * ((-Real.log q) * (b/r-a))) :
    0 < a*L + binFlagCount c q ∧ r < (↑(b*L) : ℝ) / ↑(a*L + binFlagCount c q) := by
  have hq' : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hu)
  have h : (binFlagCount c q : ℝ) < L * (b/r-a) := by
    apply lt_of_mul_lt_mul_right _ hq'.le
    convert (winLimit_round hq hu hc).trans_le hm using 1
    ring
  refine ⟨by positivity, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  push_cast
  have he : (L:ℝ) * (b/r-a) * r = L*b-L*a*r := by field_simp
  linarith only [mul_lt_mul_of_pos_right h hr,he]

theorem winLimit_log {x y : ℝ} (hc : 1 ≤ c) (hm : c ≤ 16*x*y) :
    Real.log c ≤ Real.log 16 + Real.log x + Real.log y := by
  have h : 0 < c := zero_lt_one.trans_le hc
  have h₀ := (h.trans_le hm).ne'
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  have he := Real.log_le_log h hm
  rwa [Real.log_mul h₁ h₂,Real.log_mul (by norm_num) (mul_ne_zero_iff.mp h₁).2] at he

theorem winLimit (hq : 0 < q) (hu : q < 1) (ha : 0 < a) (hr : 0 < r)
    (hc : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop,
      Real.log (C L) ≤ L * ((-Real.log q) * (b/r-a)-ε))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, Real.log (e L) ≤ L*ε) :
    ∀ᶠ L : ℕ in atTop, ∀ c : ℝ, 1 ≤ c → c ≤ 16*C L*e L →
      0 < a*L + binFlagCount c q ∧ r < (↑(b*L) : ℝ) / ↑(a*L + binFlagCount c q) := by
  obtain ⟨ε,hε,hc⟩ := hc
  have hp := half_pos hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((Real.log 16 + (-Real.log q)) / (ε/2))
  filter_upwards [hc,he _ hp,eventually_gt_atTop (0:ℕ),eventually_ge_atTop N]
    with L hC hE hl hn c h₁ h₂
  have hm := (div_lt_iff₀ hp).mp (hN.trans_le (Nat.cast_le.mpr hn))
  apply winLimit_finite hq hu ha hr hl h₁
  linarith only [winLimit_log h₁ h₂,hC,hE,hm]

end QuantumCommon
