import QuantumErasure.Coordinates

namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

omit [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
private theorem gram_transport
    (A : Matrix ι α ℂ) (B : Matrix ι β ℂ) (L : Matrix α α ℂ) (R : Matrix β β ℂ)
    (hL : (Aᴴ * A - L).PosSemidef) (hR : (Bᴴ * B - R).PosSemidef)
    (hG : (fromBlocks L (Aᴴ * B) (Aᴴ * B)ᴴ R).PosSemidef)
    (U : Matrix α α ℂ) (V : Matrix β β ℂ) :
    ((A * U)ᴴ * (A * U) - Uᴴ * L * U).PosSemidef ∧
    ((B * V)ᴴ * (B * V) - Vᴴ * R * V).PosSemidef ∧
    (fromBlocks (Uᴴ * L * U) ((A * U)ᴴ * (B * V))
      ((A * U)ᴴ * (B * V))ᴴ (Vᴴ * R * V)).PosSemidef := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      using hL.conjTranspose_mul_mul_same U
  · simpa only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      using hR.conjTranspose_mul_mul_same V
  · simpa only [fromBlocks_conjTranspose, Matrix.conjTranspose_zero, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using hG.conjTranspose_mul_mul_same (fromBlocks U 0 0 V)

omit [DecidableEq α] in
private theorem weighted_trace (U L : Matrix α α ℂ) :
    ((U * Uᴴ) * L).trace = (Uᴴ * L * U).trace := by
  rw [Matrix.trace_mul_cycle Uᴴ L U]

private theorem undo_trace (U V L : Matrix α α ℂ) (h : V * U = 1) :
    ((U * Uᴴ) * (Vᴴ * L * V)).trace = L.trace := by
  rw [weighted_trace, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
    h, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

omit [DecidableEq ι] in
/-- Absorb invertible column weights into the two preparations, or return to
    support coordinates where the failure traces are weighted by U Uᴴ and V Vᴴ.
    This holds even for frames that are not isometries. -/
theorem frame_failure_gram_iff
    (A : Matrix ι α ℂ) (B : Matrix ι β ℂ) (U : Matrix α α ℂ) (V : Matrix β β ℂ)
    (hu : IsUnit U) (hv : IsUnit V) (p q : ℝ) :
    FailureGram (A * U) (B * V) p q ↔
      ∃ L : Matrix α α ℂ, ∃ R : Matrix β β ℂ,
        (Aᴴ * A - L).PosSemidef ∧ (Bᴴ * B - R).PosSemidef ∧
        (fromBlocks L (Aᴴ * B) (Aᴴ * B)ᴴ R).PosSemidef ∧
        ((U * Uᴴ) * L).trace.re ≤ p ∧ ((V * Vᴴ) * R).trace.re ≤ q := by
  constructor
  · rintro ⟨L, R, hL, hR, hG, h0, h1⟩
    obtain ⟨u, hu1, hu2⟩ : ∃ u, U * u = 1 ∧ u * U = 1 := by
      obtain ⟨u, rfl⟩ := hu
      exact ⟨↑u⁻¹, u.val_inv, u.inv_val⟩
    obtain ⟨v, hv1, hv2⟩ : ∃ v, V * v = 1 ∧ v * V = 1 := by
      obtain ⟨v, rfl⟩ := hv
      exact ⟨↑v⁻¹, v.val_inv, v.inv_val⟩
    have hh := gram_transport (A * U) (B * V) L R hL hR hG u v
    rw [Matrix.mul_assoc A, hu1, Matrix.mul_one, Matrix.mul_assoc B, hv1, Matrix.mul_one] at hh
    exact ⟨uᴴ * L * u, vᴴ * R * v, hh.1, hh.2.1, hh.2.2,
      by rwa [undo_trace U u L hu2], by rwa [undo_trace V v R hv2]⟩
  · rintro ⟨L, R, hL, hR, hG, h0, h1⟩
    have hh := gram_transport A B L R hL hR hG U V
    rw [weighted_trace] at h0 h1
    exact ⟨Uᴴ * L * U, Vᴴ * R * V, hh.1, hh.2.1, hh.2.2, h0, h1⟩

end QuantumErasure
