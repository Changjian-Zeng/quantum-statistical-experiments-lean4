import QuantumCommon.CornerFinal
import QuantumCommon.WeightGeneral

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open CatalystCenterPetz
open scoped Kronecker
variable {N k : ℕ} {ι τ : Type} [Fintype ι]
  [Fintype τ] {X P K : Matrix ι ι ℂ} {J F : Matrix ι τ ℂ}
  {L : Matrix τ τ ℂ}

/-- Two equations suffice to recognize a support projector. -/
theorem layer_support_commute (hp : P.IsHermitian)
    (hk : K.IsHermitian) (hc : K * X = X * K)
    (he : P * X = X) (hf : ∃ D, X * D = P) : K * P = P * K := by
  obtain ⟨D,hd⟩ := hf
  have h : P * K * P = K * P := by
    calc
      _ = P * K * (X * D) := by rw [hd]
      _ = K * (X * D) := by rw [← Matrix.mul_assoc, Matrix.mul_assoc P K, hc, ← Matrix.mul_assoc, he, ← hc, Matrix.mul_assoc]
      _ = K * P := by rw [hd]
  have hh := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,hp.eq,hk.eq,← Matrix.mul_assoc] at hh
  exact h.symm.trans hh

/-- A full eigenspace is invariant. Selecting only some tied vectors would
not justify the implication in the second hypothesis. -/
theorem layer_invariant {T : Matrix ι ι ℂ} {c : ℂ}
    (he : T * J = c • J)
    (hf : ∀ V : Matrix ι τ ℂ, T * V = c • V → J * (Jᴴ * V) = V)
    (hc : K * T = T * K) : K * J = J * (Jᴴ * K * J) := by
  rw [Matrix.mul_assoc Jᴴ]
  exact (hf (K * J) (by rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, he, Matrix.mul_smul])).symm

theorem layer_compress_commute (hx : X.IsHermitian) (hk : K.IsHermitian)
    (hl : L.IsHermitian) (hc : K * X = X * K) (hf : X * F = J)
    (hi : K * J = J * L) : L * (Jᴴ * F) = (Jᴴ * F) * L := by
  have hi' := congrArg Matrix.conjTranspose hi
  rw [conjTranspose_mul,conjTranspose_mul,hk.eq,hl.eq] at hi'
  have he : Jᴴ = Fᴴ * X := by rw [← hf,conjTranspose_mul,hx.eq]
  calc
    _ = Jᴴ * K * F := by rw [← Matrix.mul_assoc, ← hi']
    _ = Fᴴ * (K * (X * F)) := by rw [he, Matrix.mul_assoc Fᴴ X K, ← hc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = _ := by rw [hf,hi,he, Matrix.mul_assoc Fᴴ X, hf,Matrix.mul_assoc]


end QuantumCommon
