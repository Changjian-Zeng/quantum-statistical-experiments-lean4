import CbsBound

namespace LinearPreparation
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure CriticalBlockStructure
open scoped MatrixOrder ComplexOrder Kronecker

/-- One choice of constants for every domination factor and every upper bound. -/
theorem linear_schedule {H : ℕ} (hH : 0 < H) {t : ℕ} (ht : 0 < t) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ c B : ℝ, 1 ≤ c → Real.logb 2 c ≤ B →
      ∃ l : ℕ, l*t ≤ ⌈a+b*B⌉₊ ∧ (1/2 : ℝ)^l ≤ 1/4 ∧
        (H : ℝ) * (4 * (1/2 : ℝ)^l) * c ≤ 1 := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from hH)
  let A := Real.logb 2 (4 * H)
  have ha : 0 ≤ A := Real.logb_nonneg (by norm_num) (by linarith)
  refine ⟨(A+1)*t,t,by positivity,by positivity,?_⟩
  intro c B hc hb
  have hB := (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hc).trans hb
  have hc' : 0 < c := by linarith
  let l := ⌈A+B⌉₊
  have hu : 4 * (H:ℝ) * c ≤ (2:ℝ)^l := by
    rw [← Real.rpow_natCast]
    apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp
    rw [Real.logb_mul (by positivity) (by positivity)]
    exact (add_le_add_right hb A).trans (Nat.le_ceil _)
  refine ⟨l,?_,?_,?_⟩
  · have hl : (l:ℝ) ≤ A+B+1 := (Nat.ceil_lt_add_one (add_nonneg ha hB)).le
    have hm : ((l*t:ℕ) : ℝ) ≤ (A+1)*t + t*B := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) t)]
    exact_mod_cast hm.trans (Nat.le_ceil _)
  · have h4 : (4:ℝ) ≤ (2:ℝ)^l :=
      (show (4:ℝ) ≤ 4 * H * c by nlinarith).trans hu
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by norm_num) h4
  · rw [div_pow,one_pow]
    field_simp
    nlinarith

end LinearPreparation
