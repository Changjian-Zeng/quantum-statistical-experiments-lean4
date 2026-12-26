import QuantumCommon.PulseWord
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ]

theorem pulse_word_star {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    {W : Matrix τ τ ℂ} {K : Matrix (κ × τ) (ι × τ) ℂ}
    (ha : A ∈ unitaryGroup ι ℂ) (hb : B ∈ unitaryGroup κ ℂ)
    (hw : W ∈ unitaryGroup τ ℂ)
    (h : K * (A ⊗ₖ W) = (B ⊗ₖ W) * K) :
    K * (Aᴴ ⊗ₖ Wᴴ) = (Bᴴ ⊗ₖ Wᴴ) * K := by
  have h₁ : (Bᴴ ⊗ₖ Wᴴ) * (B ⊗ₖ W) = 1 := by
    rw [← mul_kronecker_mul, show Bᴴ * B = 1 from hb.1, show Wᴴ * W = 1 from hw.1,
      one_kronecker_one]
  have h₂ : (A ⊗ₖ W) * (Aᴴ ⊗ₖ Wᴴ) = 1 := by
    rw [← mul_kronecker_mul, show A * Aᴴ = 1 from ha.2, show W * Wᴴ = 1 from hw.2,
      one_kronecker_one]
  have h₃ := congrArg (fun M => (Bᴴ ⊗ₖ Wᴴ) * M * (Aᴴ ⊗ₖ Wᴴ)) h
  rw [Matrix.mul_assoc, Matrix.mul_assoc K, h₂, Matrix.mul_one,
    ← Matrix.mul_assoc, h₁, Matrix.one_mul] at h₃
  exact h₃.symm

theorem pulse_word_intertwine {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}
    {W : ℝ → Matrix τ τ ℂ} {K : Matrix (κ × τ) (ι × τ) ℂ}
    (hx : ∀ t, X t ∈ unitaryGroup ι ℂ) (hy : ∀ t, Y t ∈ unitaryGroup κ ℂ)
    (hw : ∀ t, W t ∈ unitaryGroup τ ℂ)
    (h : ∀ t, K * (X t ⊗ₖ W t) = (Y t ⊗ₖ W t) * K)
    (w : List (ℝ × Bool)) :
    K * (pulseWord X w ⊗ₖ pulseWord W w) = (pulseWord Y w ⊗ₖ pulseWord W w) * K := by
  induction w with
  | nil => simp [pulseWord]
  | cons z w ih =>
    obtain ⟨t,b⟩ := z
    have h' := pulse_word_star (hx t) (hy t) (hw t) (h t)
    cases b <;> simp only [pulseWord, Bool.false_eq_true, ite_false, ite_true,
      mul_kronecker_mul] <;> rw [← Matrix.mul_assoc K] <;> first | rw [h t, Matrix.mul_assoc, ih, Matrix.mul_assoc] | rw [h', Matrix.mul_assoc, ih, Matrix.mul_assoc]

end QuantumCommon
