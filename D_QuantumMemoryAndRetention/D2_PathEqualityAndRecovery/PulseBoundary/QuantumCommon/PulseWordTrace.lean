import QuantumCommon.PulseWordTensor

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ]

theorem pulse_word_channel (K : CPTPMap ι κ)
    {A ρ : Matrix ι ι ℂ} {B σ : Matrix κ κ ℂ}
    (hstate : K.apply ρ = σ) (h : ∀ j, K.kraus j * A = B * K.kraus j) :
    trace (ρ*A) = trace (σ*B) := by
  have he : K.apply (A*ρ) = B * K.apply ρ := by
    change (∑ j, K.kraus j * (A*ρ) * (K.kraus j)ᴴ) =
      B * (∑ j, K.kraus j * ρ * (K.kraus j)ᴴ)
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Matrix.mul_assoc, h j, Matrix.mul_assoc B, Matrix.mul_assoc B]
  rw [trace_mul_comm, ← K.apply_trace (A*ρ), he, hstate, trace_mul_comm]

theorem pulse_word_product
    {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ} {W : ℝ → Matrix τ τ ℂ}
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ} {ω : Matrix τ τ ℂ}
    (hx : ∀ t, X t ∈ unitaryGroup ι ℂ) (hy : ∀ t, Y t ∈ unitaryGroup κ ℂ)
    (hw : ∀ t, W t ∈ unitaryGroup τ ℂ)
    (K : CPTPMap (ι × τ) (κ × τ)) (hstate : K.apply (ρ ⊗ₖ ω) = σ ⊗ₖ ω)
    (hint : ∀ j t, K.kraus j * (X t ⊗ₖ W t) = (Y t ⊗ₖ W t) * K.kraus j)
    (w : List (ℝ × Bool)) :
    trace (ρ * pulseWord X w) * trace (ω * pulseWord W w) =
    trace (σ * pulseWord Y w) * trace (ω * pulseWord W w) := by
  have he := pulse_word_channel K hstate (fun j => pulse_word_intertwine hx hy hw (hint j) w)
  rwa [← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker, trace_kronecker] at he

end QuantumCommon
