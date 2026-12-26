import QuantumCommon.WinSpecEnv

/-! A single stacked family realizes the channel and all spectral tests. -/

noncomputable section
namespace QuantumCommon
open Matrix Finset QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

def winPsiStack (K : E → Matrix D I ℂ) : Matrix (D × E) I ℂ :=
  Matrix.of fun p i => K p.2 p.1 i

omit [Fintype I] [DecidableEq I] [DecidableEq D] [DecidableEq E] in
theorem winPsiStack_gram (K : E → Matrix D I ℂ) :
    (winPsiStack K)ᴴ * winPsiStack K = ∑ e, (K e)ᴴ * K e := by
  ext i j : 1
  simp only [Matrix.sum_apply, Matrix.mul_apply, winPsiStack, of_apply,
    conjTranspose_apply,Fintype.sum_prod_type]
  rw [sum_comm]

theorem winPsiStack_apply (K : E → Matrix D I ℂ) (h : (winPsiStack K)ᴴ * winPsiStack K = 1)
    (Z : Sq I) :
    (CPTPMap.ofIsometry (winPsiStack K) h).apply Z =
      ∑ e, K e * Z * (K e)ᴴ := by
  ext i j : 1
  rw [CPTPMap.ofIsometry_apply, Matrix.sum_apply]
  simp only [Matrix.mul_apply, winPsiStack, of_apply, conjTranspose_apply]

omit [Fintype I] [DecidableEq I] [DecidableEq D] in
theorem winPsiStack_mul (K : E → Matrix D I ℂ) (T : Sq D) :
    (T ⊗ₖ (1 : Sq E)) * winPsiStack K = winPsiStack (fun e => T * K e) := by
  ext ⟨i,e⟩ j : 1
  simp [Matrix.mul_apply, Fintype.sum_prod_type, winPsiStack, Matrix.one_apply,
    mul_ite, ite_mul]

omit [Fintype I] [DecidableEq I] in
theorem winPsiStack_eval {B : Sq D} (hB : B.PosDef) (K : E → Matrix D I ℂ) (f : D → ℝ) :
    binEval (winSpecQ hB (winPsiStack K)) f =
      ∑ e, binEval (binEffects ((hB.1.eigenvectorUnitary : Sq D)ᴴ * K e)) f := by
  unfold binEval winSpecQ
  rw [winPsiStack_mul]
  simp only [smul_sum]
  rw [sum_comm]
  rfl

theorem winPsiDual_eq {Ψ Φ : CPTPMap I W} (he : ∀ Z, Ψ.apply Z = Φ.apply Z) (M : Sq W) :
    meanDualApply Ψ M = meanDualApply Φ M := by
  have hu (A : Sq I) (a b : I) : (A * Matrix.single b a (1 : ℂ)).trace = A a b := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite]
  ext a b : 1
  rw [← hu (meanDualApply Ψ M) a b, ← hu (meanDualApply Φ M) a b,
    mean_dual_pairing, mean_dual_pairing, he]

end QuantumCommon
