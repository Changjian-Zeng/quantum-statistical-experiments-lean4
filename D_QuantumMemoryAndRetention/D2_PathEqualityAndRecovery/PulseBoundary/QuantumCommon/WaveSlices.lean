import QuantumCommon.WaveBands

/-! A finite decomposition into an initial half-line and clipped unit intervals. -/
noncomputable section
namespace QuantumCommon
open Matrix

variable {F : Type} [Fintype F] [DecidableEq F]

def waveSlice (W : Matrix F F ℂ) (E : F → ℝ) (t z : ℝ) : ℕ → Matrix F F ℂ
  | 0 => waveBelow W E t
  | l + 1 => waveBand W E (min z (t + l)) (min z (t + l + 1))

variable (W : Matrix F F ℂ) (E : F → ℝ) {t z : ℝ} {N R : ℕ}

theorem wave_slice_sum (ht : t ≤ z) (N : ℕ) :
    ∑ i ∈ Finset.range (N+1), waveSlice W E t z i =
      waveBelow W E (min z (t+N)) := by
  induction N with
  | zero => simp [waveSlice, min_eq_right ht]
  | succ n ih =>
    have h : min z (t+n) ≤ min z (t+n+1) :=
      min_le_min le_rfl (le_add_of_nonneg_right zero_le_one)
    rw [Finset.sum_range_succ, ih, waveSlice, ← wave_below_sub W E h, add_sub_cancel,
      Nat.cast_succ, ← add_assoc]

theorem wave_slice_vec (ht : t ≤ z) (N : ℕ) (x : F → ℂ) :
    ∑ i ∈ Finset.range (N+1), waveSlice W E t z i *ᵥ x =
      waveBelow W E (min z (t+N)) *ᵥ x := by
  rw [← Matrix.sum_mulVec, wave_slice_sum W E ht N]

theorem wave_slice_last (ht : t ≤ z) (hz : z ≤ t+(N:ℝ)) (x : F → ℂ) :
    ∑ i ∈ Finset.range (N+1), waveSlice W E t z i *ᵥ x =
      waveBelow W E z *ᵥ x := by
  rw [wave_slice_vec W E ht, min_eq_left hz]

theorem wave_slice_keep (ht : t ≤ z) (hz : t+(R:ℝ) ≤ z) (x : F → ℂ) :
    ∑ i ∈ Finset.range (R+1), waveSlice W E t z i *ᵥ x =
      waveBelow W E (t+R) *ᵥ x := by
  rw [wave_slice_vec W E ht, min_eq_right hz]

theorem wave_slice_peel (ht : t ≤ z) (hz : z ≤ t+(N:ℝ)) (x : F → ℂ) :
    ∑ i ∈ Finset.range N, waveSlice W E t z (i+1) *ᵥ x =
      waveBand W E t z *ᵥ x := by
  have h := wave_slice_last W E ht hz x
  rw [Finset.sum_range_succ', show waveSlice W E t z 0 = waveBelow W E t from rfl] at h
  rw [← wave_below_sub W E ht, Matrix.sub_mulVec]
  exact eq_sub_of_add_eq h

end QuantumCommon
