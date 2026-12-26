import QuantumCommon.Core

/-! Equally spaced points in a closed interval. -/
namespace QuantumCommon

def bandGrid (z H s w : ℝ) {m : ℕ} (t : Fin m → ℝ) : Prop :=
  (∀ i, z-H ≤ t i ∧ t i ≤ z) ∧ (∀ i j, i ≠ j → s*w ≤ |t i - t j|)

theorem band_mesh (z : ℝ) {H s w : ℝ} (hH : 0 ≤ H) (hs : 0 < s) (hw : 0 < w) :
    ∃ m : ℕ, ∃ t : Fin m → ℝ, bandGrid z H s w t ∧ H / (s*w) ≤ (m : ℝ) := by
  let m := ⌊H/(s*w)⌋₊ + 1
  let t (i : Fin m) := z - (i.val : ℝ) * (s*w)
  have hsw := mul_pos hs hw
  have hdist (i j : Fin m) (h : i < j) : s*w ≤ |t i - t j| := by
    have h' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from h)
    refine le_trans ?_ (le_abs_self _)
    unfold t
    linarith only [mul_le_mul_of_nonneg_right h' hsw.le]
  refine ⟨m, t, ⟨?_, ?_⟩, ?_⟩
  · intro i
    have hi : i.val ≤ ⌊H/(s*w)⌋₊ := Nat.le_of_lt_succ i.isLt
    have h : (i.val : ℝ) ≤ H/(s*w) :=
      (Nat.cast_le.mpr hi).trans (Nat.floor_le (div_nonneg hH hsw.le))
    exact ⟨sub_le_sub_left ((le_div_iff₀ hsw).mp h) z, sub_le_self _ (by positivity)⟩
  · intro i j h
    rcases lt_or_gt_of_ne h with h' | h'
    · exact hdist i j h'
    rw [abs_sub_comm]
    exact hdist j i h'
  unfold m
  rw [Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

end QuantumCommon
