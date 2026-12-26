import QuantumCommon.WinLimitCore

/-! Ordinary real limsup needs an upper bound for the sequence.
An eventual lower bound by one is used for the reverse implications. -/

noncomputable section
namespace QuantumCommon
open Filter Asymptotics
set_option maxHeartbeats 1200000

variable {C e : ℕ → ℝ} {t : ℝ}

theorem winLimit_limsup
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun L : ℕ => Real.log (C L) / L))
    (h : limsup (fun L : ℕ => Real.log (C L) / L) atTop < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop, Real.log (C L) ≤ L * (t-ε) := by
  obtain ⟨s,hs,ht⟩ := exists_between h
  refine ⟨t-s,sub_pos.mpr ht,?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hs hb,eventually_gt_atTop (0 : ℕ)] with L hl hp
  rw [sub_sub_cancel,mul_comm]
  exact (div_lt_iff₀ (by positivity : 0 < (L:ℝ))).mp hl |>.le

theorem winLimit_limsup_iff (hC : ∀ᶠ L : ℕ in atTop, 1 ≤ C L) :
    (IsBoundedUnder (· ≤ ·) atTop (fun L : ℕ => Real.log (C L) / L) ∧
      limsup (fun L : ℕ => Real.log (C L) / L) atTop < t) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop, Real.log (C L) ≤ L * (t-ε) := by
  refine ⟨fun h => winLimit_limsup h.1 h.2,?_⟩
  rintro ⟨ε,hε,h⟩
  have h₀ : ∀ᶠ L : ℕ in atTop, 0 ≤ Real.log (C L) / L := by
    filter_upwards [hC] with L hl
    exact div_nonneg (Real.log_nonneg hl) (by positivity)
  have h₁ : ∀ᶠ L : ℕ in atTop, Real.log (C L) / L ≤ t-ε := by
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with L hl hp
    rw [div_le_iff₀ (by positivity : 0 < (L:ℝ)),mul_comm]
    exact hl
  exact ⟨⟨t-ε,h₁⟩,(limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop h₀)
    h₁).trans_lt (sub_lt_self t hε)⟩

theorem winLimit_littleO
    (h : (fun L : ℕ => Real.log (e L)) =o[atTop] (fun L => (L:ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, Real.log (e L) ≤ L*ε := by
  intro ε hε
  filter_upwards [h.bound hε] with L hl
  apply (le_abs_self _).trans
  simpa only [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ L from Nat.cast_nonneg L),mul_comm ε] using hl

theorem winLimit_littleO_iff (he : ∀ᶠ L : ℕ in atTop, 1 ≤ e L) :
    ((fun L : ℕ => Real.log (e L)) =o[atTop] (fun L => (L:ℝ))) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, Real.log (e L) ≤ L*ε := by
  refine ⟨winLimit_littleO,fun h => isLittleO_iff.mpr fun ε hε => ?_⟩
  filter_upwards [he,h ε hε] with L hm hl
  simpa only [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ L from Nat.cast_nonneg L),
    abs_of_nonneg (Real.log_nonneg hm),mul_comm ε] using hl

end QuantumCommon
