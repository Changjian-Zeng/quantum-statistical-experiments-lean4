import QuantumCommon.WinMomentBound

/-! Explicit bounds for a single start and for the repeated repair flags. -/
noncomputable section
namespace QuantumCommon

set_option maxHeartbeats 900000

variable {q c e : ℝ}

theorem winFlag_mono (hq : 0 ≤ q) (hu : q < 1) (hc : 1 ≤ c) (he : c ≤ e) :
    binFlagCount c q ≤ binFlagCount e q := by
  rw [← binFlag_count _ hc hq hu]
  exact ((binFlag_count _ (hc.trans he) hq hu).mpr le_rfl).trans
    (one_div_le_one_div_of_le (zero_lt_one.trans_le hc) he)

theorem winFlag_mul (hq : 0 ≤ q) (hu : q < 1) (hc : 1 ≤ c) (he : 1 ≤ e) :
    binFlagCount (c*e) q ≤ binFlagCount c q + binFlagCount e q := by
  rw [← binFlag_count _ (one_le_mul_of_one_le_of_one_le hc he) hq hu, pow_add,
    one_div, mul_inv]
  have h₁ := (binFlag_count _ hc hq hu).mpr le_rfl
  have h₂ := (binFlag_count _ he hq hu).mpr le_rfl
  rw [one_div] at h₁ h₂
  exact mul_le_mul h₁ h₂ (pow_nonneg hq _) (inv_nonneg.mpr (zero_le_one.trans hc))

theorem winFlag_pow (hq : 0 ≤ q) (hu : q < 1) (hc : 1 ≤ c) (p : ℕ) :
    binFlagCount (c^p) q ≤ p * binFlagCount c q := by
  rw [← binFlag_count _ (one_le_pow₀ hc) hq hu, mul_comm, pow_mul, ← one_pow (M := ℝ) p,
    ← div_pow]
  exact pow_le_pow_left₀ (pow_nonneg hq _) ((binFlag_count _ hc hq hu).mpr le_rfl) p

theorem winMoment_repair (hq : 0 ≤ q) (hu : q < 1) (hc : 1 ≤ c) (he : 1 ≤ e)
    {p : ℕ} (hp : (2:ℝ)^p < 16*c) :
    binFlagCount (2^p * e) q ≤ binFlagCount c q + binFlagCount e q + 4 * binFlagCount 2 q := by
  have h₁ : binFlagCount ((2:ℝ)^p) q ≤ binFlagCount (16*c) q :=
    winFlag_mono hq hu (one_le_pow₀ (by norm_num)) hp.le
  have h₂ := winFlag_mul hq hu (show (1:ℝ) ≤ 16 by norm_num) hc
  have h₃ := winFlag_mul hq hu (show (1:ℝ) ≤ 2^p from one_le_pow₀ (by norm_num)) he
  have h₄ := winFlag_pow hq hu (show (1:ℝ) ≤ 2 by norm_num) 4
  rw [show (2:ℝ)^4 = 16 by norm_num] at h₄
  omega

theorem winMoment_start (hq : 0 ≤ q) (hu : q < 1) (N : ℕ) :
    binStartCount N q ≤ binFlagCount 2 q + N * binFlagCount (3/2) q := by
  have hm : 1 ≤ (3/2:ℝ) := by norm_num
  have h₂ : 1 ≤ (2:ℝ) := by norm_num
  have h := winFlag_mul hq hu h₂ (one_le_pow₀ hm (n := N))
  have hl := winFlag_pow hq hu hm N
  refine le_trans ?_ (h.trans (Nat.add_le_add_left hl _))
  rw [← binStart_count _ _ hq hu]
  exact ((binFlag_count _ (one_le_mul_of_one_le_of_one_le h₂
    (one_le_pow₀ hm (n := N))) hq hu).mpr le_rfl).trans
      (one_div_le_one_div_of_le (mul_pos (binNorm_pos N) (by positivity))
        (mul_le_mul_of_nonneg_right (binNorm_lt N).le (by positivity)))

theorem winMoment_cubic (hq : 0 ≤ q) (hu : q < 1) {K W : ℕ} (hk : K ≤ W) :
    binStartCount (binLength K) q ≤ binFlagCount 2 q + 3 * W^3 * binFlagCount (3/2) q := by
  have h : binLength K ≤ 3 * W^3 := by
    rw [binLength, pow_succ, sq, ← mul_assoc, ← mul_assoc]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hk) ((Nat.sub_le _ _).trans hk)) ((Nat.sub_le _ _).trans hk))
  exact (winMoment_start hq hu _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

end QuantumCommon
