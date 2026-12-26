import BlockDiagMemory.Basic

/-! Exact output-length thresholds and their finite-block rate supremum. -/
namespace QuantumCommon

/-- The first binary example has a boundary at exactly one output per four inputs. -/
theorem quarter_iff (n m : ℕ) : ((1/2 : ℝ)^n * 16^m ≤ 1) ↔ 4*m ≤ n := by
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2^n), mul_one,
    show (16 : ℝ) = 2^4 by norm_num, ← pow_mul]
  exact pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)

/-- Before taking integer parts, the logarithmic bound is a linear constraint. -/
theorem threshold_linear (s r : ℝ) (n m : ℕ) (hs : 0 < s) (hr : 1 < r) :
    (s^n * r^m ≤ 1) ↔ (m : ℝ) ≤ (n : ℝ) * Real.log (1/s) / Real.log r := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  rw [← Real.log_nonpos_iff (by positivity : 0 ≤ s^n * r^m),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div one_ne_zero hs.ne', Real.log_one, le_div_iff₀ (Real.log_pos hr)]
  constructor <;> intro h <;> linarith

/-- The exact integer boundary, also for zero inputs. -/
theorem threshold_floor (s r : ℝ) (n m : ℕ) (hs : 0 < s) (hs' : s < 1) (hr : 1 < r) :
    (s^n * r^m ≤ 1) ↔ m ≤ ⌊(n:ℝ) * Real.log (1/s) / Real.log r⌋₊ := by
  have hl := Real.log_pos ((one_lt_div hs).mpr hs')
  have hr' := Real.log_pos hr
  rw [threshold_linear s r n m hs hr, Nat.le_floor_iff (by positivity)]

/-- The supremum of the finite-block slopes is the log ratio.
No assumption that an integer pair attains the supremum is required. -/
theorem threshold_sup (s r : ℝ) (hs : 0 < s) (hs' : s < 1) (hr : 1 < r) :
    IsLUB {v : ℝ | ∃ n m : ℕ, 0 < n ∧ s^n * r^m ≤ 1 ∧ v = (m:ℝ)/n}
      (Real.log (1/s) / Real.log r) := by
  let a := Real.log (1/s) / Real.log r
  have ha : 0 < a := div_pos (Real.log_pos ((one_lt_div hs).mpr hs')) (Real.log_pos hr)
  have hcrit (n m : ℕ) : s^n * r^m ≤ 1 ↔ (m : ℝ) ≤ a * n := by
    rw [threshold_linear s r n m hs hr, mul_comm a, ← mul_div_assoc]
  constructor
  · rintro v ⟨n, m, hn, h, rfl⟩
    exact (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr ((hcrit n m).mp h)
  · intro b hb
    by_contra! h
    have hd : 0 < a - b := sub_pos.mpr h
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (a - b))
    have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hn0 : 0 < n := by exact_mod_cast hn'
    let m := ⌊a * n⌋₊
    have hm : (m : ℝ) ≤ a * n := Nat.floor_le (by positivity)
    have hub : (m : ℝ) / n ≤ b := hb ⟨n, m, hn0, (hcrit n m).mpr hm, rfl⟩
    have hbound := (div_le_iff₀ hn').mp hub
    have hfloor : a * n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hbig := (div_lt_iff₀ hd).mp hn
    linarith

end QuantumCommon
