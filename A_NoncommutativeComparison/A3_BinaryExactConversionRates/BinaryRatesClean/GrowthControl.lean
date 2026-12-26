import PureGrid

noncomputable section
namespace CircleLimits
open CongruentForms

theorem remove_power {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 < C) (d : ℕ)
    (h : ∀ m : ℕ, 0 < m → a^m ≤ C * ((m:ℝ)+1)^d * b^m) : a ≤ b := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  apply growth_limit (k := k + d) ha hb.le (by norm_num : (0 : ℝ) < 1)
  intro m hm
  rw [Real.rpow_one, Real.rpow_one, pow_add]
  have one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have c : C ≤ ((m : ℝ) + 1)^k :=
    hk.le.trans (pow_le_pow_left₀ (by norm_num) (by linarith) k)
  exact (h m hm).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul c le_rfl (by positivity) (hC.le.trans c)) (pow_nonneg hb.le m))

end CircleLimits

#print axioms CircleLimits.remove_power
