import QuantumCommon.WinPsiStack

/-! A fixed Stinespring isometry for the given channel and embedding.
Compression to the product dimension leaves the full adjoint unchanged. -/

noncomputable section
namespace QuantumCommon
open Matrix Finset QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I W D : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype D] [DecidableEq D] {J' : Matrix D W ℂ} {B : Sq D}

theorem winPsi_kraus (Ψ : CPTPMap I W) (hj : J'ᴴ * J' = 1) (hB : B.PosDef) :
    ∃ V : Matrix (D × Fin Ψ.krausLen) I ℂ, ∃ hv : Vᴴ * V = 1,
      (∀ Z : Sq I, (CPTPMap.ofIsometry V hv).apply Z = J' * Ψ.apply Z * J'ᴴ) ∧
      (∀ f : D → ℝ, binEval (winSpecQ hB V) f =
        meanDualApply Ψ (binEval (binEffects ((hB.1.eigenvectorUnitary : Sq D)ᴴ * J')) f)) := by
  let K := fun e => J' * Ψ.kraus e
  have hv : (winPsiStack K)ᴴ * winPsiStack K = 1 := by
    rw [winPsiStack_gram]
    simpa only [K,conjTranspose_mul,Matrix.mul_assoc, ← Matrix.mul_assoc J'ᴴ J',hj,
      Matrix.one_mul] using Ψ.trace_preserving
  refine ⟨_,hv,fun Z => ?_,fun f => ?_⟩
  · rw [winPsiStack_apply]
    simp only [K, CPTPMap.apply, CPMap.apply, Matrix.mul_sum, Matrix.sum_mul,
      conjTranspose_mul, Matrix.mul_assoc]
  · rw [winPsiStack_eval]
    simp only [K, meanDualApply, binEffects_eval, conjTranspose_mul, Matrix.mul_assoc]

theorem winPsi (Ψ : CPTPMap I W) (hj : J'ᴴ * J' = 1) (hB : B.PosDef) :
    ∃ V : Matrix (D × Fin (Fintype.card (I × W))) I ℂ, ∃ hv : Vᴴ * V = 1,
      (∀ Z : Sq I, (CPTPMap.ofIsometry V hv).apply Z = J' * Ψ.apply Z * J'ᴴ) ∧
      (∀ f : D → ℝ, binEval (winSpecQ hB V) f =
        meanDualApply Ψ (binEval (binEffects ((hB.1.eigenvectorUnitary : Sq D)ᴴ * J')) f)) := by
  obtain ⟨Φ,hc,he⟩ := kraus_of_choi_psd Ψ.toLinearMap Ψ.apply_trace
    (channel_choi_psd _ (kraus_channel Ψ))
  have hp : ∀ Z, Φ.apply Z = Ψ.apply Z := he
  rw [← hc]
  obtain ⟨V,hv,h₁,h₂⟩ := winPsi_kraus Φ hj hB
  exact ⟨V,hv,fun Z => by rw [h₁,hp], fun f => (h₂ f).trans (winPsiDual_eq hp _)⟩

end QuantumCommon
