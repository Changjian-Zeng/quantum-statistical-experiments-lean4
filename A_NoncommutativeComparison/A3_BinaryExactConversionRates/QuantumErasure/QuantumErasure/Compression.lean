import QuantumErasure.Coordinates
import QuantumErasure.Slack

namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The two support overlap operators are lower bounds in Loewner order.
    Taking the Schur complement only at the identity also covers singular L and R. -/
theorem compression_order (L : Matrix α α ℂ) (R : Matrix β β ℂ) (C : Matrix α β ℂ)
    (hl : (1 - L).PosSemidef) (hr : (1 - R).PosSemidef)
    (hg : (fromBlocks L C Cᴴ R).PosSemidef) :
    (L - C * Cᴴ).PosSemidef ∧ (R - Cᴴ * C).PosSemidef := by
  have h0 : (fromBlocks L C Cᴴ 1).PosSemidef := by
    simpa only [fromBlocks_add, add_zero, add_sub_cancel] using
      hg.add (blockDiagonal_psd (Matrix.PosSemidef.zero (n := α)) hr)
  have h1 : (fromBlocks 1 C Cᴴ R).PosSemidef := by
    simpa only [fromBlocks_add, add_zero, add_sub_cancel] using
      hg.add (blockDiagonal_psd hl (Matrix.PosSemidef.zero (n := β)))
  let : Invertible (1 : Matrix α α ℂ) := invertibleOne
  let : Invertible (1 : Matrix β β ℂ) := invertibleOne
  constructor
  · simpa using (Matrix.PosDef.fromBlocks₂₂ L C Matrix.PosDef.one).mp h0
  · simpa using (Matrix.PosDef.fromBlocks₁₁ C R Matrix.PosDef.one).mp h1

private theorem weighted_mono {a M N : Matrix α α ℂ} (ha : a.PosSemidef)
    (h : (N - M).PosSemidef) :
    (a * M).trace.re ≤ (a * N).trace.re := by
  have ht := posSemidef_trace_re_nonneg (h.conjTranspose_mul_mul_same (CFC.sqrt a))
  rw [Matrix.trace_mul_cycle, prep_factor ha, Matrix.mul_sub, Matrix.trace_sub,
    Complex.sub_re] at ht
  exact sub_nonneg.mp ht

/-- Each failure mass dominates the mass of the other support. The weights
    can be arbitrary positive matrices and need not be normalized. -/
theorem compression_bound (L : Matrix α α ℂ) (R : Matrix β β ℂ) (C : Matrix α β ℂ)
    (a : Matrix α α ℂ) (b : Matrix β β ℂ) (ha : a.PosSemidef) (hb : b.PosSemidef)
    (hl : (1 - L).PosSemidef) (hr : (1 - R).PosSemidef)
    (hg : (fromBlocks L C Cᴴ R).PosSemidef) :
    (a * (C * Cᴴ)).trace.re ≤ (a * L).trace.re ∧
    (b * (Cᴴ * C)).trace.re ≤ (b * R).trace.re := by
  obtain ⟨h0, h1⟩ := compression_order L R C hl hr hg
  exact ⟨weighted_mono ha h0, weighted_mono hb h1⟩

end QuantumErasure
