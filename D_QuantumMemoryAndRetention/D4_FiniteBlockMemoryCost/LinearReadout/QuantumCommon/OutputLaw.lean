import Converse
import QuantumCommon.BlockRate

/-! Converting multiplicative bounds to affine output constraints and
asymptotic upper bounds. No closure under combining blocks is needed. -/
namespace QuantumCommon
open Filter

theorem slope_from_mass {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q < 1)
    {n k : ℕ} (h : p^n ≤ q^k) :
    (k:ℝ) ≤ (Real.log p / Real.log q) * n := by
  have hl := Real.log_le_log (pow_pos hp n) h
  rw [Real.log_pow, Real.log_pow] at hl
  rw [div_mul_eq_mul_div]
  apply (le_div_iff_of_neg (Real.log_neg hq hq1)).mpr
  rwa [mul_comm (Real.log p)]

/-- A constant prefactor contributes an additive cost independent of
both block lengths. -/
theorem slope_from_prefactor {p q b : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q < 1)
    (hb : 0 < b) {n k : ℕ} (h : p^n ≤ b*q^k) :
    (k:ℝ) ≤ (Real.log p / Real.log q) * n + Real.log b / (-Real.log q) := by
  have hl := Real.log_le_log (pow_pos hp n) h
  rw [Real.log_pow, Real.log_mul hb.ne' (pow_pos hq k).ne', Real.log_pow] at hl
  rw [div_mul_eq_mul_div, div_neg, ← sub_eq_add_neg, ← sub_div]
  apply (le_div_iff_of_neg (Real.log_neg hq hq1)).mpr
  linarith only [hl]

theorem slope_from_double {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q < 1)
    {n k : ℕ} (h : p^n ≤ 2*q^k) :
    (k:ℝ) ≤ (Real.log p / Real.log q) * n + Real.log 2 / (-Real.log q) :=
  slope_from_prefactor hp hq hq1 (by norm_num) h

/-- An eventual uniform affine bound controls the limsup of the best
ratio even if the feasible relation has no concatenation property. -/
theorem best_affine_limsup {F : ℕ → ℕ → Prop} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, F n m → (m:ℝ) ≤ r * n + c) :
    limsup (QRate.best F) atTop ≤ r := by
  rw [← div_one r]
  apply QRate.best_limsup hr zero_lt_one
  intro s hs
  rw [div_one] at hs
  obtain ⟨N,hN⟩ := exists_nat_gt (c / (s-r))
  filter_upwards [h, eventually_ge_atTop N, eventually_ge_atTop 1] with n hf hn hn1
  intro m hm
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfar := (div_lt_iff₀ (sub_pos.mpr hs)).mp (hN.trans_le (Nat.cast_le.mpr hn))
  apply (div_le_iff₀ hn').mpr
  linarith only [hf m hm, hfar]

end QuantumCommon

