import QuantumCommon.WinBase

/-! Simultaneous coordinate change for a channel and its adjoint. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I J W D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    {T : Matrix I J ℂ} {R : Matrix W D ℂ}

theorem winFaceSwap_channel (Ψ : CPTPMap I W) (ht : Tᴴ * T = 1) (hr : R * Rᴴ = 1) :
    ∃ Φ : CPTPMap J D, Φ.krausLen = Ψ.krausLen ∧
      (∀ Z, Φ.apply Z = Rᴴ * Ψ.apply (T * Z * Tᴴ) * R) ∧
      (∀ Y, meanDualApply Φ (Rᴴ * Y * R) = Tᴴ * meanDualApply Ψ Y * T) := by
  let K := fun i => Rᴴ * Ψ.kraus i * T
  have hu (i) : (K i)ᴴ * K i = Tᴴ * ((Ψ.kraus i)ᴴ * Ψ.kraus i) * T := by
    simp only [K,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R Rᴴ,hr,Matrix.one_mul]
  have hk : ∑ i, (K i)ᴴ * K i = 1 := by
    simp_rw [hu]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,Ψ.trace_preserving,Matrix.mul_one,ht]
  let Φ : CPTPMap J D := ⟨⟨Ψ.krausLen,K⟩,hk⟩
  refine ⟨Φ,rfl,fun Z => ?_,fun Y => ?_⟩
  · change (∑ i, K i * Z * (K i)ᴴ) = Rᴴ *
      (∑ i, Ψ.kraus i * (T * Z * Tᴴ) * (Ψ.kraus i)ᴴ) * R
    simp only [K,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  · change (∑ i, (K i)ᴴ * (Rᴴ * Y * R) * K i) =
      Tᴴ * (∑ i, (Ψ.kraus i)ᴴ * Y * Ψ.kraus i) * T
    rw [Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [K,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R Rᴴ,hr,Matrix.one_mul,← Matrix.mul_assoc R Rᴴ,hr,
      Matrix.one_mul]

end QuantumCommon
