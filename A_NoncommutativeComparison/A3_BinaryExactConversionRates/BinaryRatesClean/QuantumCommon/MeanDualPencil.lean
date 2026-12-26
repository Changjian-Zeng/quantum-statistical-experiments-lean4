import QuantumCommon.MeanDualPath
import QuantumCommon.MeanFrameUnique
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Simultaneous transpose is invisible to the characteristic polynomial
of every complex linear combination of any finite list of path values.
Neither a common path parameter nor fixed ordered row labels are required. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

theorem mean_dual_pencil {T : Type} [Fintype T]
    (u : T → ℂ) (M : T → Sq I) :
    (∑ k, u k • (M k)ᵀ).charpoly = (∑ k, u k • M k).charpoly := by
  have e : (∑ k, u k • (M k)ᵀ) = (∑ k, u k • M k)ᵀ := by
    ext i j
    simp only [transpose_apply,Matrix.sum_apply,Matrix.smul_apply]
  rw [e,Matrix.charpoly_transpose]

theorem mean_dual_joint {T : Type} [Fintype T]
    (A B M N : T → Sq I) (s : T → ℝ) (u : T → ℂ)
    (hm : ∀ k, HasMean (A k) (B k) (s k) (M k))
    (hn : ∀ k, HasMean (A k)ᵀ (B k)ᵀ (s k) (N k)) :
    (∑ k, u k • N k).charpoly = (∑ k, u k • M k).charpoly := by
  have e : N = fun k => (M k)ᵀ := funext fun k =>
    hasMean_unique (hn k) (mean_dual_witness (hm k))
  rw [e]
  exact mean_dual_pencil u M

def meanSamePencils {τ : Type} (X Y : τ → Sq I) : Prop :=
  ∀ (T : Type) [Fintype T] (i j : T → τ) (s : T → ℝ) (u : T → ℂ)
    (M N : T → Sq I), (∀ k, HasMean (X (i k)) (X (j k)) (s k) (M k)) →
    (∀ k, HasMean (Y (i k)) (Y (j k)) (s k) (N k)) →
    (∑ k, u k • N k).charpoly = (∑ k, u k • M k).charpoly

theorem mean_dual_pencils {τ : Type} (X : τ → Sq I) :
    meanSamePencils X (fun i => (X i)ᵀ) := by
  intro T f i j s u M N hm hn
  exact mean_dual_joint (fun k => X (i k)) (fun k => X (j k)) M N s u hm hn

end QuantumCommon
