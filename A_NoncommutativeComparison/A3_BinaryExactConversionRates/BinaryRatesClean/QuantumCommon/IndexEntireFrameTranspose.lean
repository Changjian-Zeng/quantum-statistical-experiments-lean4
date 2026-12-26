import QuantumCommon.IndexPath
import QuantumCommon.MeanDualPath

/-! Simultaneous transposition preserves every ordered sequence of mean traces. -/
namespace QuantumCommon
open Matrix QCert

variable {I τ : Type} [Fintype I] [DecidableEq I]
    {X : τ → Sq I} {i : τ} {l : List (τ × Set.Icc (0:ℝ) 1)} {M N : Sq I}

theorem indexPath_transpose (h : IndexPath X i l M) :
    IndexPath (fun j => (X j)ᵀ) i l Mᵀ := by
  induction l generalizing M with
  | nil =>
    rw [IndexPath] at h ⊢
    rw [h]
  | cons a l ih =>
    obtain ⟨j,s⟩ := a
    rw [IndexPath] at h ⊢
    obtain ⟨P,hP,hM⟩ := h
    exact ⟨Pᵀ, ih hP, mean_dual_witness hM⟩

theorem indexPath_transpose_iff :
    IndexPath (fun j => (X j)ᵀ) i l Mᵀ ↔ IndexPath X i l M := by
  refine ⟨fun h => ?_, indexPath_transpose⟩
  simpa only [transpose_transpose] using indexPath_transpose h

theorem indexPath_transpose_trace (h : IndexPath X i l M)
    (g : IndexPath (fun j => (X j)ᵀ) i l N) : M.trace = N.trace := by
  rw [indexPath_unique g (indexPath_transpose h), trace_transpose]

end QuantumCommon
