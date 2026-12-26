import QuantumCommon.TargetFloor
import QuantumCommon.PhaseSaddle

/-! The last retained entry, with exact treatment of both axes. -/
noncomputable section
namespace QuantumCommon
open Real

def targetAxis (c s : ℝ) (h j : ℕ) : ℝ :=
  √(h.choose j) * (c^(h-j)*s^j)

def targetEstimate (c s : ℝ) (h i j : ℕ) : ℝ :=
  if i = 0 then targetAxis c s h j
  else if j = 0 then targetAxis c s h i
  else √(π/8) * phaseAmplitude c s (phaseRadius c s h j i) h j i

variable {h i j : ℕ} {c s γ : ℝ}

theorem target_axis (hc : 0 < c) (hs : 0 < s) (h j : ℕ) :
    |spinEntry c s h 0 j| = targetAxis c s h j := by
  rw [spinEntry, spin_coeff_zero, Nat.choose_zero_right, Nat.cast_one, div_one,
    abs_of_nonneg (by positivity)]
  rfl

theorem target_estimate (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1)
    (hi : i ≤ h) (hj : j ≤ h) (hγ : 0 < γ) (hg : targetGap c s h i j γ) :
    |spinEntry c s h i j| ≤ targetEstimate c s h i j := by
  unfold targetEstimate
  split
  · rename_i hi'
    rw [hi', target_axis hc hs]
  · rename_i hi'
    split
    · rename_i hj'
      rw [spin_entry_symm c s hi hj, hj', target_axis hc hs]
    · have h₀ : 0 < i := Nat.pos_of_ne_zero hi'
      have hx := hg.1
      have hi' : i < h := by
        refine lt_of_le_of_ne hi ?_
        rintro rfl
        rw [sub_self, sqrt_zero, mul_zero] at hx
        exact (not_lt.mpr hx) (by positivity)
      have hd : 0 < (h:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi')
      have hgap : 0 < phaseGap c s h j i :=
        pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hg.2) (by positivity : 0 ≤ 1+γ)
      exact (phase_saddle hc hs hu hj h₀ hi' hx hgap).2.1

end QuantumCommon
