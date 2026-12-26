import QuantumCommon.Core

/-! Transposing source and target together transports a Kraus family.
This does not implement transposition by a channel on the source. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {ι ο τ : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]

omit [DecidableEq ι] [DecidableEq ο] [Fintype ι] [Fintype ο] in
private theorem adjoint_transposed (A : Matrix ο ι ℂ) : ((Aᴴ)ᵀ)ᴴ = Aᵀ := by
  ext i j
  simp

def conjugateChannel (Φ : CPTPMap ι ο) : CPTPMap ι ο where
  krausLen := Φ.krausLen
  kraus r := ((Φ.kraus r)ᴴ)ᵀ
  trace_preserving := by
    have ht := congrArg Matrix.transpose Φ.trace_preserving
    simpa only [transpose_sum, transpose_mul, transpose_one, adjoint_transposed] using ht

theorem conjugate_apply (Φ : CPTPMap ι ο) (A : Matrix ι ι ℂ) :
    (conjugateChannel Φ).apply Aᵀ = (Φ.apply A)ᵀ := by
  simp only [CPTPMap.apply, CPMap.apply, conjugateChannel, transpose_sum,
    transpose_mul, adjoint_transposed, Matrix.mul_assoc]
  rfl

theorem transpose_exact_iff (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) :
    Exact (fun i => (X i)ᵀ) (fun i => (Y i)ᵀ) ↔ Exact X Y := by
  constructor
  · rintro ⟨Φ, h⟩
    refine ⟨conjugateChannel Φ, fun i => ?_⟩
    simpa only [transpose_transpose, h] using
      (conjugate_apply Φ (X i)ᵀ).trans (congrArg Matrix.transpose (h i))
  · rintro ⟨Φ, h⟩
    exact ⟨conjugateChannel Φ, fun i =>
      (conjugate_apply Φ (X i)).trans (congrArg Matrix.transpose (h i))⟩

theorem transpose_readout_iff (X : τ → Matrix ι ι ℂ) (p : τ → ο → ℂ) :
    Exact (fun i => (X i)ᵀ) (fun i => diagonal (p i)) ↔
      Exact X (fun i => diagonal (p i)) := by
  simpa only [diagonal_transpose] using transpose_exact_iff X (fun i => diagonal (p i))

end QuantumCommon
