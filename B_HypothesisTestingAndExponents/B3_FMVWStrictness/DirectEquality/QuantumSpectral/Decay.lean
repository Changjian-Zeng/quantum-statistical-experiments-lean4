import QuantumSpectral.Window

namespace QuantumSpectral
open Filter

/-- One threshold works for every real z at a given index. -/
theorem absorb {x y : ℝ} (lt : x < y) (C : ℝ) :
    ∀ᶠ n in atTop, ∀ z : ℝ, scale y n * z ≤ C → scale x n * z ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (y - x))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z hz
  have bound : C ≤ (n : ℝ) * (y - x) :=
    (div_le_iff₀ (sub_pos.mpr lt)).mp (hN.le.trans (Nat.cast_le.mpr hn))
  have law : scale (y - x) n * scale x n = scale y n := by
    rw [scale, scale, scale, ← Real.exp_add, ← mul_add, sub_add_cancel]
  apply (mul_le_mul_iff_right₀ (scale_pos (y - x) n)).mp
  rw [← mul_assoc, law, mul_one]
  exact hz.trans (bound.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

end QuantumSpectral
