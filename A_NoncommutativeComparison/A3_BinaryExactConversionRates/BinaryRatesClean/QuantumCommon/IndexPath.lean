import QuantumCommon.IndexEntireFrameTensor
import QuantumCommon.MeanFrameUnique
import QuantumCommon.MeanTrace
import QuantumCommon.MeanWitness

/-! An ordered iteration of two-input matrix means. Each step can
return to a row that has already occurred. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

def IndexPath (X : τ → Sq I) (i : τ) : List (τ × Set.Icc (0:ℝ) 1) → Sq I → Prop
  | [], A => A = X i
  | (j,s)::p, A => ∃ B, IndexPath X i p B ∧ HasMean B (X j) s.val A

theorem indexPath_unique {P : Sq I} (h : IndexPath X i l M) (g : IndexPath X i l P) :
    M = P := by
  induction l generalizing M P with
  | nil => simp only [IndexPath] at *; exact h.trans g.symm
  | cons a l ih =>
    obtain ⟨j,s⟩ := a
    rw [IndexPath] at h
    obtain ⟨B,hB,hB'⟩ := h
    rw [IndexPath] at g
    obtain ⟨C,hC,hC'⟩ := g
    rw [ih hB hC] at hB'
    exact hasMean_unique hB' hC'

theorem indexPath_tensor (h : IndexPath X i l M) (g : IndexPath Y i l N) :
    IndexPath (fun k => X k ⊗ₖ Y k) i l (M ⊗ₖ N) := by
  induction l generalizing M N with
  | nil =>
    simp only [IndexPath] at *
    rw [h,g]
  | cons a l ih =>
    obtain ⟨j,s⟩ := a
    rw [IndexPath] at h ⊢
    obtain ⟨B,hB,hB'⟩ := h
    rw [IndexPath] at g
    obtain ⟨C,hC,hC'⟩ := g
    exact ⟨_,ih hB hC,hasMean_tensor hB' hC'⟩

theorem indexPath_power (h : IndexPath X i l M) (n : ℕ) :
    IndexPath (fun k => tensorPowerMat (X k) n) i l (tensorPowerMat M n) := by
  induction l generalizing M with
  | nil =>
    simp only [IndexPath] at *
    rw [h]
  | cons a l ih =>
    obtain ⟨j,s⟩ := a
    rw [IndexPath] at h ⊢
    obtain ⟨B,hB,hB'⟩ := h
    exact ⟨_,ih hB,indexMean_tensorPower hB' n⟩

end QuantumCommon
