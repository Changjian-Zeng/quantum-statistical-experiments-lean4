import QuantumCommon.WaveExpansion
import QuantumCommon.WaveSlices

/-! Vector families at the full and retained endpoints of a clipped decomposition. -/
noncomputable section
namespace QuantumCommon
open Matrix

variable {I F : Type} [Fintype F] [DecidableEq F]
    (W : I → Matrix F F ℂ) (E : I → F → ℝ) (t z : ℝ) (u : I → F → ℂ)
    {N R : ℕ} {A : ℝ}

def wavePieces (l : ℕ) (i : I) : F → ℂ :=
  waveSlice (W i) (E i) t z l *ᵥ u i

theorem wave_pieces_sum (ht : t ≤ z) (N : ℕ) :
    (fun i => waveBelow (W i) (E i) (min z (t+N)) *ᵥ u i) =
      waveSum (wavePieces W E t z u) (N+1) := by
  funext i
  exact (wave_slice_vec (W i) (E i) ht N (u i)).symm

theorem wave_pieces_last (ht : t ≤ z) (hz : z ≤ t+(N:ℝ)) :
    (fun i => waveBelow (W i) (E i) z *ᵥ u i) =
      waveSum (wavePieces W E t z u) (N+1) := by
  funext i
  exact (wave_slice_last (W i) (E i) ht hz (u i)).symm

theorem wave_pieces_keep (ht : t ≤ z) (hz : t+(R:ℝ) ≤ z) :
    (fun i => waveBelow (W i) (E i) (t+R) *ᵥ u i) =
      waveSum (wavePieces W E t z u) (R+1) := by
  funext i
  exact (wave_slice_keep (W i) (E i) ht hz (u i)).symm

theorem wave_pieces_strip (ht : t ≤ z) (hz : t+(R:ℝ) ≤ z) (hA : 0 ≤ A) :
    (fun i => waveBand (W i) (E i) (t-A) (t+R) *ᵥ u i) =
      fun i => waveSum (wavePieces W E t z u) (R+1) i -
        waveBelow (W i) (E i) (t-A) *ᵥ u i := by
  rw [← wave_pieces_keep W E t z u ht hz]
  funext i
  have h : t-A ≤ t+(R:ℝ) :=
    (sub_le_self _ hA).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [← wave_below_sub (W i) (E i) h, Matrix.sub_mulVec]

end QuantumCommon
