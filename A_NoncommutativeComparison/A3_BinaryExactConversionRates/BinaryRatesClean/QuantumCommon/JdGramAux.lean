import QuantumCommon.JdGramRay
import QuantumCommon.JdGramJoin

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

variable {I O F τ : Type} {δ : τ → Type}

theorem jdGram_restrict [Fintype τ] [∀ i, Fintype (δ i)] [DecidableEq (Σ i, δ i)]
    (A : Matrix I (Σ i, δ i) ℂ) (i : τ) (X : Matrix (δ i) (δ i) ℂ) :
    A * (insertCol i * X * (insertCol (δ := δ) i)ᴴ) * Aᴴ = columns A i * X * (columns A i)ᴴ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (insertCol _ )ᴴ,
    ← conjTranspose_mul, times_insert]

theorem jdGram_normalize [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype F] [DecidableEq F]
    {Z : τ → Matrix I I ℂ} {S : τ → Matrix O O ℂ} {R : τ → Matrix F F ℂ}
    (hZ : ∀ i, (Z i).trace = 1) (hS : ∀ i, (S i).PosSemidef) (hR : ∀ i, (R i).trace = 1)
    (q : τ → ℂ) (h : Exact Z (fun i => fromBlocks (S i) 0 0 (q i • R i))) :
    Exact Z (fun i => fromBlocks (S i) 0 0 (((1 - (S i).trace.re : ℝ) : ℂ) • R i)) := by
  obtain ⟨Φ,hΦ⟩ := h
  refine ⟨Φ, fun i => ?_⟩
  dsimp only at hΦ ⊢
  have ht : (fromBlocks (S i) 0 0 (q i • R i)).trace = 1 := by
    rw [← hΦ i, Φ.apply_trace, hZ]
  have eq : (S i).trace + (q i • R i).trace = 1 := by
    simpa [Matrix.trace, Fintype.sum_sum_type] using ht
  rw [trace_smul, hR, smul_eq_mul, mul_one] at eq
  have hre : ((S i).trace.re : ℂ) = (S i).trace := by
    exact Complex.ext rfl (Complex.nonneg_iff.mp (hS i).trace_nonneg).2
  rw [hΦ, Complex.ofReal_sub, Complex.ofReal_one, hre, ← eq, add_sub_cancel_left]

end QuantumCommon
