import QuantumCommon.WaveSlices
import QuantumCommon.WaveProj

/-! Bounding a clipped interval by the entire tail beyond its untruncated endpoint. -/
namespace QuantumCommon
open Matrix

variable {F : Type} [Fintype F] [DecidableEq F]
    (W : Matrix F F ℂ) (E : F → ℝ) (hu : Wᴴ * W = 1)

include hu

theorem wave_slice_zero (t z : ℝ) (x : F → ℂ) :
    waveNorm (waveSlice W E t z 0 *ᵥ x)^2 ≤ waveNorm x ^ 2 := by
  obtain ⟨he,hi⟩ := wave_below W E hu t
  exact pow_le_pow_left₀ (waveNorm_nonneg _) (wave_contract _ he hi x) 2

theorem wave_slice_kill (t z : ℝ) (l : ℕ) :
    waveSlice W E t z (l+1) * waveBelow W E (t+l) = 0 := by
  rw [waveSlice, waveBand, waveBelow, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ Wᴴ W, hu, Matrix.mul_one, Matrix.mul_assoc W (diagonal _),
    diagonal_mul_diagonal]
  have h : (fun i => (if min z (t+l) < E i ∧ E i ≤ min z (t+l+1) then (1 : ℂ) else 0) *
      (if E i ≤ t+l then 1 else 0)) = (fun _ => 0) := by
    funext i
    by_cases hi : E i ≤ t+l
    · have he : ¬(min z (t+l) < E i ∧ E i ≤ min z (t+l+1)) := by
        rintro ⟨h₁,h₂⟩
        exact h₁.not_ge (le_min (h₂.trans (min_le_left _ _)) hi)
      rw [ite_eq_right he, zero_mul]
    · simp [hi]
  rw [h, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

theorem wave_slice_tail (t z : ℝ) (l : ℕ) (x : F → ℂ) :
    waveNorm (waveSlice W E t z (l+1) *ᵥ x)^2 ≤
      waveNorm ((1 - waveBelow W E (t+l)) *ᵥ x)^2 := by
  have hp : (waveSlice W E t z (l+1)).IsHermitian ∧
      waveSlice W E t z (l+1) * waveSlice W E t z (l+1) = waveSlice W E t z (l+1) :=
    wave_band W E hu _ _
  have h := wave_contract _ hp.1 hp.2 ((1 - waveBelow W E (t+l)) *ᵥ x)
  rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, wave_slice_kill W E hu,
    sub_zero] at h
  exact pow_le_pow_left₀ (waveNorm_nonneg _) h 2

end QuantumCommon
